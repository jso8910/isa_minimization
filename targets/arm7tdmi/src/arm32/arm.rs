//! ARM-state reference interpreter for profiling and differential execution.
//! Ordinary instructions cost one cycle, including failed predicates.
use super::core_profile::{
    CONTROL, MODE_SVC, MODE_UND, Supervisor, VECTOR_SWI, VECTOR_UNDEFINED, bank_of, spsr_of,
    undefined_word,
};
use super::program::{EXTRA, Program, TEXT};
use anyhow::{Result, bail, ensure};

#[derive(Default, Clone, Copy, Debug, PartialEq)]
pub(super) struct Flags {
    pub(super) n: bool,
    pub(super) z: bool,
    pub(super) c: bool,
    pub(super) v: bool,
}
impl Flags {
    pub(super) fn pass(self, cc: u32) -> bool {
        let ok = match cc >> 1 {
            0 => self.z,
            1 => self.c,
            2 => self.n,
            3 => self.v,
            4 => self.c && !self.z,
            5 => self.n == self.v,
            6 => !self.z && self.n == self.v,
            _ => true,
        };
        ok ^ (cc & 1 != 0)
    }
}
pub(super) fn condition_table(cc: u32) -> u16 {
    (0..16)
        .filter(|&x| {
            Flags {
                z: x & 1 != 0,
                c: x & 2 != 0,
                n: x & 4 != 0,
                v: x & 8 != 0,
            }
            .pass(cc)
        })
        .fold(0, |table, x| table | 1 << x)
}

/// Encodings that mean something this interpreter does not implement, and
/// which the decoder below would otherwise execute as a neighbouring
/// instruction: MRS/MSR (TST..CMN without S), the architecturally undefined
/// space, LDM/STM with the S bit, multiply/swap-space words that are not
/// MUL, MULL or SWP (including SWP with nonzero SBZ bits), halfword stores
/// with signed SH, coprocessor instructions and SWI. The core profile
/// decides what SWI and undefined words do (`core_profile.rs`).
pub(super) fn unsupported(w: u32) -> bool {
    let class = w >> 25 & 7;
    let multiply_space = class == 0 && w & 0x90 == 0x90;
    let psr_transfer = class <= 1 && !multiply_space && w >> 23 & 3 == 2 && w >> 20 & 1 == 0;
    let bx = w & 0x0ffffff0 == 0x012fff10;
    let multiply_or_swap =
        w & 0x0fc000f0 == 0x90 || w & 0x0f8000f0 == 0x00800090 || w & 0x0fb00ff0 == 0x01000090;
    let sh = w >> 5 & 3;
    let bad_halfword =
        multiply_space && !multiply_or_swap && (sh == 0 || (w >> 20 & 1 == 0 && sh != 1));
    (psr_transfer && !bx)
        || (class == 3 && w & 0x10 != 0)
        || (class == 4 && w >> 22 & 1 != 0)
        || bad_halfword
        || class >= 6
}

pub fn shift(x: u32, kind: u32, mut n: u32, reg: bool, c: bool) -> (u32, bool) {
    if n == 0 {
        if reg || kind == 0 {
            return (x, c);
        }
        if kind == 3 {
            return (x >> 1 | ((c as u32) << 31), x & 1 != 0);
        }
        n = 32
    }
    match kind {
        0 => (
            x.checked_shl(n).unwrap_or(0),
            n <= 32 && x >> (32 - n) & 1 != 0,
        ),
        1 => (
            x.checked_shr(n).unwrap_or(0),
            n <= 32 && x >> (n - 1) & 1 != 0,
        ),
        2 => (
            ((x as i32) >> n.min(31)) as u32,
            x >> (n - 1).min(31) & 1 != 0,
        ),
        _ => {
            let r = x.rotate_right(n);
            (r, r >> 31 != 0)
        }
    }
}
#[derive(Default, Clone, Copy)]
pub struct Frequency {
    pub fetched: u64,
    pub taken: u64,
    pub loop_extra: u64,
}
pub struct Run {
    pub counts: Vec<Frequency>,
    pub cycles: u64,
    pub status: u32,
    pub stdout: Vec<u8>,
    pub data: Vec<u8>,
}
impl Run {
    pub fn same(&self, other: &Self) -> bool {
        self.status == other.status && self.stdout == other.stdout && self.data == other.data
    }
}
pub(super) struct Cpu {
    pub(super) r: [u32; 16],
    pub(super) f: Flags,
    pub(super) mem: Vec<u8>,
    pub(super) status: Option<u32>,
    pub(super) output: Vec<u8>,
    /// Modes, banks and SPSRs of the `Supervisor` core profile. `None` is
    /// the `Testbench` profile used for every run.
    pub(super) core: Option<Supervisor>,
}
impl Cpu {
    /// Exception entry (manual 3.9.1). Returns the vector.
    fn enter(&mut self, mode: u32, vector: u32, pc: u32) -> u32 {
        let core = self.core.as_mut().expect("supervisor profile");
        let f = self.f;
        let cpsr = (f.n as u32) << 31
            | (f.z as u32) << 30
            | (f.c as u32) << 29
            | (f.v as u32) << 28
            | core.ctl[CONTROL];
        core.ctl[spsr_of(bank_of(mode)).unwrap()] = cpsr;
        core.switch_bank(&mut self.r, bank_of(mode));
        core.ctl[CONTROL] = core.ctl[CONTROL] & 0x40 | 0x80 | mode;
        self.r[14] = pc.wrapping_add(4);
        vector
    }
    /// SPSR to CPSR for an S-form write to the PC, in a mode with an SPSR.
    fn restore_spsr(&mut self) {
        let Some(core) = self.core.as_mut() else {
            return;
        };
        let Some(spsr) = spsr_of(core.bank()) else {
            return;
        };
        let spsr = core.ctl[spsr];
        core.switch_bank(&mut self.r, bank_of(spsr));
        core.ctl[CONTROL] = spsr & 0xff;
        self.f = Flags {
            n: spsr >> 31 & 1 != 0,
            z: spsr >> 30 & 1 != 0,
            c: spsr >> 29 & 1 != 0,
            v: spsr >> 28 & 1 != 0,
        };
    }
    fn load(&self, a: u32, n: usize) -> Result<u32> {
        let p = a as usize;
        ensure!(
            p >= 0x8000 && p + n <= self.mem.len(),
            "read {p:x} at {:x}",
            self.r[15].wrapping_sub(8)
        );
        let mut buf = [0; 4];
        buf[..n].copy_from_slice(&self.mem[p..p + n]);
        Ok(u32::from_le_bytes(buf))
    }
    fn store(&mut self, a: u32, n: usize, v: u32) -> Result<()> {
        match a {
            0xffff0000 => self.output.push(v as u8),
            0xffff0004 => self.status = Some(v),
            _ => {
                let p = a as usize;
                ensure!(
                    p >= 0x8000 && p + n <= self.mem.len().min(EXTRA as usize),
                    "write {p:x} at {:x}",
                    self.r[15].wrapping_sub(8)
                );
                self.mem[p..p + n].copy_from_slice(&v.to_le_bytes()[..n])
            }
        }
        Ok(())
    }
    fn set(&mut self, d: usize, x: u32, next: &mut u32) {
        if d == 15 {
            *next = x & !3
        } else {
            self.r[d] = x
        }
    }
    pub(super) fn step(&mut self, w: u32, pc: u32) -> Result<u32> {
        let mut next = pc.wrapping_add(4);
        self.r[15] = pc.wrapping_add(8);
        if !self.f.pass(w >> 28) {
            return Ok(next);
        }
        if self.core.is_some() {
            if w >> 24 & 15 == 15 {
                return Ok(self.enter(MODE_SVC, VECTOR_SWI, pc));
            }
            if undefined_word(w) {
                return Ok(self.enter(MODE_UND, VECTOR_UNDEFINED, pc));
            }
        }
        ensure!(!unsupported(w), "unsupported instruction {w:08x} at {pc:x}");
        let bit = |i: u32| w >> i & 1 != 0;
        let (rn, rd, rs, rm) = (
            (w >> 16 & 15) as usize,
            (w >> 12 & 15) as usize,
            (w >> 8 & 15) as usize,
            (w & 15) as usize,
        );
        let (a, d, s, m) = (self.r[rn], self.r[rd], self.r[rs], self.r[rm]);
        let update = bit(20);
        match w >> 25 & 7 {
            5 => {
                if bit(24) {
                    self.r[14] = next
                }
                next = super::branch_target(pc, w)
            }
            4 => {
                let mut list = w & 65535;
                let len = list.count_ones() * 4;
                let base = if bit(23) { a } else { a.wrapping_sub(len) };
                let written_back = if bit(23) { a.wrapping_add(len) } else { base };
                let mut addr = base.wrapping_add(4 * (bit(23) == bit(24)) as u32);
                // Manual 4.11.6: the base is written back after the first
                // transfer. An LDM that loads the base keeps the loaded
                // value, so write back first and let the load overwrite it.
                if bit(21) && update {
                    self.r[rn] = written_back
                }
                let mut first = true;
                while list != 0 {
                    let i = list.trailing_zeros() as usize;
                    list &= list - 1;
                    if update {
                        let v = self.load(addr, 4)?;
                        self.set(i, v, &mut next)
                    } else {
                        // An STM stores the original base only when the base
                        // is the first register stored, else the new base.
                        let v = match i {
                            15 => pc.wrapping_add(12),
                            _ if i == rn && bit(21) && !first => written_back,
                            _ => self.r[i],
                        };
                        self.store(addr, 4, v)?
                    }
                    first = false;
                    addr = addr.wrapping_add(4);
                }
                if bit(21) && !update {
                    self.r[rn] = written_back
                }
            }
            0 if w & 0x0ffffff0 == 0x012fff10 => {
                ensure!(m & 1 == 0, "Thumb jump at {pc:x}");
                next = m & !3
            }
            0 if w & 0x0fb00ff0 == 0x01000090 => {
                let n = if bit(22) { 1 } else { 4 };
                let v = self.load(a, n)?;
                self.store(a, n, m)?;
                self.r[rd] = v;
            }
            0 if w & 0x0fc000f0 == 0x90 => {
                let v = m.wrapping_mul(s).wrapping_add(if bit(21) { d } else { 0 });
                self.r[rn] = v;
                if update {
                    self.f.n = v >> 31 != 0;
                    self.f.z = v == 0
                }
            }
            0 if w & 0x0f8000f0 == 0x00800090 => {
                let extend = |x: u32| {
                    if bit(22) {
                        x as i32 as i64 as u64
                    } else {
                        x as u64
                    }
                };
                let v = extend(m).wrapping_mul(extend(s)).wrapping_add(if bit(21) {
                    (a as u64) << 32 | d as u64
                } else {
                    0
                });
                self.r[rn] = (v >> 32) as u32;
                self.r[rd] = v as u32;
                if update {
                    self.f.n = v >> 63 != 0;
                    self.f.z = v == 0
                }
            }
            0 | 2 | 3 if bit(26) || w & 0x90 == 0x90 => {
                let half = !bit(26);
                let offset = if half {
                    if bit(22) { w >> 4 & 240 | w & 15 } else { m }
                } else if bit(25) {
                    shift(m, w >> 5 & 3, w >> 7 & 31, false, self.f.c).0
                } else {
                    w & 4095
                };
                let sum = if bit(23) {
                    a.wrapping_add(offset)
                } else {
                    a.wrapping_sub(offset)
                };
                let addr = if bit(24) { sum } else { a };
                let n = if half {
                    if bit(5) { 2 } else { 1 }
                } else if bit(22) {
                    1
                } else {
                    4
                };
                if !bit(24) || bit(21) {
                    self.r[rn] = sum
                }
                if update {
                    let mut v = self.load(addr, n)?;
                    if half && bit(6) {
                        v = if n == 1 {
                            v as i8 as u32
                        } else {
                            v as i16 as u32
                        }
                    }
                    self.set(rd, v, &mut next)
                } else {
                    self.store(addr, n, if rd == 15 { pc.wrapping_add(12) } else { d })?
                }
            }
            0 | 1 => {
                // Manual 4.5.5: with a register-specified shift the PC
                // operand (Rn or Rm) reads 12 bytes ahead, not 8.
                let a = if !bit(25) && bit(4) && rn == 15 {
                    pc.wrapping_add(12)
                } else {
                    a
                };
                let (b, carry) = if bit(25) {
                    let x = imm(w);
                    (
                        x,
                        if w & 0xf00 == 0 {
                            self.f.c
                        } else {
                            x >> 31 != 0
                        },
                    )
                } else {
                    shift(
                        if bit(4) && rm == 15 {
                            pc.wrapping_add(12)
                        } else {
                            m
                        },
                        w >> 5 & 3,
                        if bit(4) { s & 255 } else { w >> 7 & 31 },
                        bit(4),
                        self.f.c,
                    )
                };
                // ARM subtraction is addition with a complemented operand and carry-in.
                let op = w >> 21 & 15;
                let c = self.f.c;
                let mut arith = None;
                let result = match op {
                    0 | 8 => a & b,
                    1 | 9 => a ^ b,
                    12 => a | b,
                    13 => b,
                    14 => a & !b,
                    15 => !b,
                    _ => {
                        let (x, y, k) = match op {
                            2 | 10 => (a, !b, true),
                            3 => (b, !a, true),
                            4 | 11 => (a, b, false),
                            5 => (a, b, c),
                            6 => (a, !b, c),
                            7 => (b, !a, c),
                            _ => unreachable!(),
                        };
                        let sum = x as u64 + y as u64 + k as u64;
                        let z = sum as u32;
                        arith = Some((sum >> 32 != 0, (!(x ^ y) & (x ^ z)) >> 31 != 0));
                        z
                    }
                };
                let writes_result = !(8..=11).contains(&op);
                // Manual 4.5.4: an S-form write to the PC moves SPSR to
                // CPSR instead of setting flags. The testbench profile has
                // no SPSR, so NZCV stay unchanged (see core_profile.rs).
                let restores = update && writes_result && rd == 15;
                if update && !restores {
                    self.f.n = result >> 31 != 0;
                    self.f.z = result == 0;
                    (self.f.c, self.f.v) = arith.unwrap_or((carry, self.f.v));
                }
                if writes_result {
                    self.set(rd, result, &mut next)
                }
                if restores {
                    self.restore_spsr()
                }
            }
            _ => bail!("unsupported instruction {w:08x} at {pc:x}"),
        }
        Ok(next)
    }
}
// The STOKE adapter admits only side-effect-free, flag-preserving words.
pub fn alu(words: &[u32], input: [u32; 16]) -> [u32; 16] {
    let mut cpu = Cpu {
        r: input,
        f: Flags::default(),
        mem: Vec::new(),
        status: None,
        output: Vec::new(),
        core: None,
    };
    for &w in words {
        cpu.step(w, 0).expect("register-only search");
    }
    cpu.r
}
pub fn run(p: &Program, limit: u64, deadline: std::time::Instant) -> Result<Run> {
    let mut cpu = Cpu {
        mem: vec![0; EXTRA as usize + p.extra.len() * 4 + 4],
        r: [0; 16],
        f: Flags::default(),
        status: None,
        output: vec![],
        core: None,
    };
    let mut data_start = EXTRA as usize;
    for &(addr, off, len) in &p.segments {
        ensure!(addr + len <= cpu.mem.len());
        cpu.mem[addr..addr + len].copy_from_slice(&p.bytes[off..off + len]);
        if addr > TEXT as usize && addr < EXTRA as usize {
            data_start = data_start.min(addr)
        }
    }
    let mut counts = vec![Frequency::default(); p.text_len / 4];
    let mut pc = TEXT;
    let mut executable = vec![false; counts.len()];
    for &(addr, _) in p.code() {
        executable[((addr - TEXT) / 4) as usize] = true
    }
    for cycles in 1..=limit {
        if cycles & 0xffff == 0 {
            ensure!(std::time::Instant::now() < deadline, "execution deadline")
        }
        if pc < EXTRA {
            let i = pc.wrapping_sub(TEXT) as usize / 4;
            ensure!(
                executable.get(i) == Some(&true),
                "execution outside ARM text at {pc:x}"
            );
            if p.extra.is_empty() {
                let count = &mut counts[i];
                count.fetched += 1;
                let w =
                    u32::from_le_bytes(cpu.mem[pc as usize..pc as usize + 4].try_into().unwrap());
                if cpu.f.pass(w >> 28) {
                    count.taken += 1;
                    let amount = cpu.r[(w >> 8 & 15) as usize];
                    let wide = w & 0x0f8000f0 == 0x00800090;
                    if wide || w & 0x0fc000f0 == 0x90 {
                        // The software multiplier runs to the highest set bit. Zero bits
                        // skip the accumulator updates and have a lower execution cost.
                        let reps = (32 - amount.leading_zeros()).max(1) as u64;
                        let adds = amount.count_ones() as u64;
                        count.loop_extra +=
                            (reps - 1) * if wide { 6 } else { 4 } + adds * if wide { 2 } else { 1 };
                    } else if w & 0x0e000090 == 0x10 {
                        count.loop_extra += ((amount & 255) as u64).saturating_sub(1) * 3
                    }
                }
            }
        } else {
            ensure!(
                ((pc - EXTRA) / 4) < p.extra.len() as u32,
                "invalid branch to {pc:x}"
            )
        }
        let w = u32::from_le_bytes(cpu.mem[pc as usize..pc as usize + 4].try_into().unwrap());
        pc = cpu.step(w, pc)?;
        if let Some(status) = cpu.status {
            // Compare globals and heap, excluding private stack spills and translated code.
            return Ok(Run {
                counts,
                cycles,
                status,
                stdout: cpu.output,
                data: cpu.mem[data_start.min(0xe00000)..0xe00000].to_vec(),
            });
        }
    }
    bail!("instruction limit {limit} at {pc:x}")
}
pub fn imm(w: u32) -> u32 {
    (w & 255).rotate_right((w >> 8 & 15) * 2)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        arm32::lower::{self, Emit},
        bdd::Bdd,
    };
    #[test]
    fn shift_boundaries() {
        assert_eq!(shift(2, 3, 0, false, true), (0x80000001, false));
        assert_eq!(shift(1, 0, 32, true, false), (0, true));
        assert_eq!(shift(0x80000001, 1, 0, false, false), (0, true));
        assert_eq!(shift(0x80000001, 2, 255, true, false), (u32::MAX, true));
        assert_eq!(shift(0x80000001, 3, 32, true, false), (0x80000001, true));
    }
    fn blank() -> Cpu {
        Cpu {
            mem: vec![0; 0x30000],
            r: [0; 16],
            f: Flags::default(),
            output: vec![],
            status: None,
            core: None,
        }
    }
    // Compare complete register and flag effects, including values not live in
    // typical C code. Running a fragment in isolation also checks branch fixups.
    #[test]
    fn differential_lowering() {
        let mut b = Bdd::new();
        let basis = lower::basis(&mut b);
        let pc = 0x10100;
        let at = 0x20000;
        let mut rand = 0x27481abbu32;
        let mut rng = || {
            rand ^= rand << 13;
            rand ^= rand >> 17;
            rand ^= rand << 5;
            rand
        };
        // Exercise both preserving all NZCV and writing N/Z while preserving
        // C/V, for every short and long multiply variant.
        let mut cases = vec![0xe1b04263, 0xe1b04063, 0xe1b04023, 0xe1b04043, 0xe1b04003];
        for base in [
            0xe0040392, 0xe0241392, 0xe0854392, 0xe0a54392, 0xe0c54392, 0xe0e54392,
        ] {
            cases.extend([base, base | 1 << 20]);
        }
        for op in 0..16 {
            let d = if (8..12).contains(&op) { 0 } else { 4 };
            let a = if op == 13 || op == 15 { 0 } else { 1 };
            for x in [
                0x2, 0x302, 0x362, 0x332, 0x352, 0x372, 0x62, 0x22, 0x42, 0xe2, 0x02000102,
                0x02000481,
            ] {
                cases.push(lower::dp(op, d, a, x | 1 << 20))
            }
        }
        for cc in 0..14 {
            let cond = cc << 28;
            for word in [
                lower::dp(12, 4, 1, 2),
                lower::dp(2, 4, 1, 2),
                lower::dp(13, 4, 0, 2 | (7 << 7)),
                lower::branch(14, pc, pc + 16),
            ] {
                cases.push((word & 0x0fffffff) | cond);
            }
        }
        for w in cases {
            for virt in [true, false] {
                let l = if virt { basis } else { 1 };
                let code = Emit::new(&b, l, pc, at, virt)
                    .lower_with_guard(w, !virt && w >> 28 < 14)
                    .unwrap_or_else(|e| panic!("{w:x} {e}"));
                for k in 0..20 {
                    let mut a = blank();
                    let mut x = blank();
                    for r in &mut a.r {
                        *r = rng()
                    }
                    a.r[13] = 0x2f000;
                    a.r[3] = match k {
                        0 => 0,
                        1 => 1,
                        2 => 32,
                        3 => 33,
                        4 => 0x80000000,
                        5 => u32::MAX,
                        _ => rng(),
                    };
                    a.f = Flags {
                        n: k & 1 != 0,
                        z: k & 3 == 2,
                        c: k & 4 != 0,
                        v: k & 8 != 0,
                    };
                    x.f = a.f;
                    x.r = a.r;
                    if virt {
                        for i in 0..15 {
                            x.store(0x8000 + i * 4, 4, a.r[i as usize]).unwrap()
                        }
                    }
                    let next = a.step(w, pc).unwrap();
                    let mut ip = at;
                    // A 255-bit register shift may also synthesize carry constants.
                    for _ in 0..4096 {
                        if ip == next {
                            break;
                        }
                        ip = x.step(code[((ip - at) / 4) as usize], ip).unwrap()
                    }
                    assert_eq!(ip, next, "word {w:08x} case {k} virtual={virt}");
                    for i in 0..15 {
                        let v = if virt {
                            x.load(0x8000 + i * 4, 4).unwrap()
                        } else {
                            x.r[i as usize]
                        };
                        assert_eq!(
                            v, a.r[i as usize],
                            "word {w:08x} case {k} virtual={virt} r{i}"
                        )
                    }
                    assert_eq!(x.f, a.f, "word {w:08x} case {k} virtual={virt}")
                }
            }
        }
    }
}
