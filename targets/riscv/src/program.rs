//! Address-stable executable editing. The linked image reserves a nearby
//! executable segment so every original slot can redirect using one JAL.
use crate::isa::Config;
use anyhow::{Context, Result, ensure};
use std::{collections::BTreeMap, fs, path::Path, process::Command, time::Instant};
use tailor_core::{
    bdd::{Bdd, Id},
    remaining,
};

pub const TEXT: u32 = 0x10000;
pub const ENTRY: u32 = TEXT + 128;
pub const DATA: u32 = 0x50000;
pub const HEAP_END: u32 = 0x7f000;
pub const EXTRA: u32 = 0x80000;
pub const RAM: usize = 0x200000;
pub const UART: u32 = 0x10000000;
pub const EXIT: u32 = UART + 4;
pub const NOP: u32 = 0x13;

pub struct Program {
    bytes: Vec<u8>,
    pub code: BTreeMap<u32, u32>,
    pub initial: Vec<u8>,
    pub text_size: usize,
    text_offset: usize,
    extra_header: usize,
    extra_section: usize,
}

fn u16_at(x: &[u8], at: usize) -> u16 {
    u16::from_le_bytes(x[at..at + 2].try_into().unwrap())
}
fn u32_at(x: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(x[at..at + 4].try_into().unwrap())
}
fn put(x: &mut [u8], at: usize, value: u32) {
    x[at..at + 4].copy_from_slice(&value.to_le_bytes());
}

impl Program {
    pub fn load(path: &Path) -> Result<Self> {
        let bytes = fs::read(path)?;
        let x = &bytes;
        ensure!(
            x.len() >= 52
                && x.starts_with(b"\x7fELF\x01\x01\x01")
                && u16_at(x, 16) == 2
                && u16_at(x, 18) == 243
                && u32_at(x, 24) == ENTRY,
            "expected a TAILOR RISC-V ELF32 executable"
        );
        ensure!(
            u32_at(x, 36) & 7 == 0,
            "ELF uses compressed code or a different floating-point ABI"
        );
        let ph = u32_at(x, 28) as usize;
        let sh = u32_at(x, 32) as usize;
        let (np, ns) = (u16_at(x, 44) as usize, u16_at(x, 48) as usize);
        ensure!(
            u16_at(x, 42) == 32
                && u16_at(x, 46) == 40
                && ph + 32 * np <= x.len()
                && sh + 40 * ns <= x.len(),
            "invalid ELF tables"
        );
        let mut initial = vec![0; RAM];
        let mut code = BTreeMap::new();
        let mut text = None;
        let mut extra = None;
        let mut loaded = Vec::new();
        for i in (ph..ph + 32 * np).step_by(32) {
            if u32_at(x, i) != 1 {
                continue;
            }
            let (off, addr, disk, mem, flags) = (
                u32_at(x, i + 4) as usize,
                u32_at(x, i + 8) as usize,
                u32_at(x, i + 16) as usize,
                u32_at(x, i + 20) as usize,
                u32_at(x, i + 24),
            );
            // GNU ld emits a zero-size PT_LOAD at address 0 for a PHDRS entry
            // whose sections are all empty (e.g. `data` when a program has no
            // globals, as in primecount). It occupies no memory, so skip it.
            if mem == 0 {
                ensure!(
                    disk == 0,
                    "load segment {} has file bytes but no memory size",
                    (i - ph) / 32
                );
                continue;
            }
            let seg = (i - ph) / 32;
            let range = format!("{addr:#x}..{:#x}", addr + mem);
            ensure!(
                addr == u32_at(x, i + 12) as usize,
                "load segment {seg} ({range}) has a physical address different from its virtual address"
            );
            ensure!(
                addr >= TEXT as usize && addr + mem <= RAM,
                "load segment {seg} ({range}) lies outside board RAM {TEXT:#x}..{RAM:#x}"
            );
            ensure!(
                off + disk <= x.len() && disk <= mem,
                "load segment {seg} ({range}) has invalid file extent"
            );
            ensure!(
                loaded.iter().all(|&(a, b)| addr + mem <= a || addr >= b),
                "load segment {seg} ({range}) overlaps another load segment"
            );
            loaded.push((addr, addr + mem));
            initial[addr..addr + disk].copy_from_slice(&x[off..off + disk]);
            if flags & 1 != 0 {
                ensure!(
                    mem == disk && disk % 4 == 0 && addr % 4 == 0,
                    "unaligned executable segment"
                );
                let slot = match addr as u32 {
                    TEXT => &mut text,
                    EXTRA => &mut extra,
                    _ => anyhow::bail!("unexpected executable segment at {addr:#x}"),
                };
                ensure!(
                    slot.replace((i, off, disk)).is_none(),
                    "duplicate executable segment"
                );
                for n in (0..disk).step_by(4) {
                    let word = u32_at(x, off + n);
                    ensure!(
                        word & 3 == 3,
                        "compressed or non-instruction word at {:#x}",
                        addr + n
                    );
                    code.insert((addr + n) as u32, word);
                }
            } else {
                ensure!(
                    addr >= DATA as usize && addr + mem <= HEAP_END as usize,
                    "data load segment {seg} ({range}) exceeds the data/heap region {DATA:#x}..{HEAP_END:#x}"
                );
            }
        }
        let (_, text_offset, text_size) = text.context("missing text load segment")?;
        let (extra_header, off, size) = extra.context("missing snippet load segment")?;
        ensure!(
            text_size <= (DATA - TEXT) as usize && (EXTRA as usize) + size < 0x180000,
            "executable exceeds reserved redirect region"
        );
        let extra_section = (sh..sh + 40 * ns)
            .step_by(40)
            .find(|&s| {
                u32_at(x, s + 12) == EXTRA
                    && u32_at(x, s + 16) as usize == off
                    && u32_at(x, s + 20) as usize == size
            })
            .context("snippet section disagrees with executable segment")?;
        Ok(Self {
            bytes,
            code,
            initial,
            text_size,
            text_offset,
            extra_header,
            extra_section,
        })
    }

    pub fn validate(&self, b: &Bdd, legal: Id) -> Result<()> {
        for (&pc, &word) in &self.code {
            ensure!(
                b.test(legal, word),
                "illegal RV instruction {word:08x} at {pc:08x}"
            );
        }
        Ok(())
    }

    pub fn save(&self, patches: &[(u32, u32)], snippets: &[u32], path: &Path) -> Result<()> {
        let mut bytes = self.bytes.clone();
        for &(pc, word) in patches {
            ensure!(
                pc >= TEXT && ((pc - TEXT) as usize) < self.text_size && pc % 4 == 0,
                "invalid rewrite site"
            );
            put(&mut bytes, self.text_offset + (pc - TEXT) as usize, word);
        }
        if !snippets.is_empty() {
            let offset = bytes.len().next_multiple_of(4096);
            bytes.resize(offset, 0);
            let size = snippets.len() * 4;
            ensure!(
                EXTRA as usize + size < 0x180000,
                "snippets exceed reserved memory"
            );
            for word in snippets {
                bytes.extend(word.to_le_bytes());
            }
            put(&mut bytes, self.extra_header + 4, offset as u32);
            put(&mut bytes, self.extra_header + 16, size as u32);
            put(&mut bytes, self.extra_header + 20, size as u32);
            put(&mut bytes, self.extra_section + 16, offset as u32);
            put(&mut bytes, self.extra_section + 20, size as u32);
        }
        fs::write(path, bytes)?;
        Ok(())
    }
}

pub fn compile(config: &Config, input: &Path, out: &Path, end: Instant) -> Result<Program> {
    let runtime = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/runtime"));
    let mut gcc = Command::new("timeout");
    gcc.arg(remaining(end)?.to_string())
        .arg(&config.gcc)
        .args([
            "-std=gnu11",
            "-O2",
            "-mabi=ilp32",
            "-mno-relax",
            "-fno-strict-aliasing",
            "-fwrapv",
            "-ffunction-sections",
            "-fdata-sections",
            "-msmall-data-limit=0",
            "-nostdlib",
            "-Wl,--gc-sections,--no-relax",
        ])
        .arg(format!("-march={}", config.march()))
        .arg("-T")
        .arg(runtime.join("link.ld"))
        .arg(runtime.join("start.S"))
        .arg(runtime.join("board.c"));
    if input.is_dir() {
        let support = input
            .parent()
            .and_then(Path::parent)
            .context("expected Embench src directory")?
            .join("support");
        gcc.args(["-DWARMUP_HEAT=0", "-DGLOBAL_SCALE_FACTOR=1", "-I"])
            .arg(&support)
            .arg(support.join("main.c"))
            .arg(support.join("beebsc.c"));
        let mut sources = fs::read_dir(input)?
            .map(|e| e.map(|d| d.path()))
            .collect::<std::io::Result<Vec<_>>>()?;
        sources.sort();
        gcc.args(
            sources
                .iter()
                .filter(|p| p.extension().is_some_and(|e| e == "c")),
        );
    } else {
        gcc.arg(input);
    }
    let elf = out.join("application_original.elf");
    gcc.args(["-Xlinker", "-Map", "-Xlinker"])
        .arg(out.join("application.map"));
    // Check configured archives before invoking GCC so a typo names the
    // field instead of surfacing as an opaque link error.
    for (field, lib) in [
        ("libc", &config.libc),
        ("libm", &config.libm),
        ("libgcc", &config.libgcc),
    ] {
        if let Some(path) = lib {
            ensure!(
                path.is_file(),
                "RV target config `{field}` {} is not a file",
                path.display()
            );
        }
    }
    // One group so libc, libm and libgcc may reference each other in any order.
    gcc.arg("-Wl,--start-group");
    match &config.libc {
        Some(lib) => gcc.arg(lib),
        None => gcc.arg("-lc"),
    };
    if let Some(lib) = &config.libm {
        gcc.arg(lib);
    }
    match &config.libgcc {
        Some(lib) => gcc.arg(lib),
        None => gcc.arg("-lgcc"),
    };
    gcc.args(["-Wl,--end-group", "-o"]).arg(&elf);
    let output = gcc.output()?;
    fs::write(out.join("compile.log"), &output.stderr)?;
    ensure!(
        output.status.success(),
        "RV GCC failed; supply RV32 {} ILP32 archives (`libc`, and `libm`/soft-float `libgcc` for floating-point or <math.h> programs) if the installed sysroot uses compressed code or floating point; see {}/compile.log",
        config.march(),
        out.display()
    );
    Program::load(&elf)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A minimal TAILOR ELF: one NOP at `TEXT`, one at `EXTRA`, and between
    /// them the zero-size data PT_LOAD at address 0 that GNU ld emits when a
    /// program (e.g. primecount) has no globals.
    fn elf(empty_data: (u32, u32)) -> Vec<u8> {
        let mut x = vec![0u8; 0x200];
        x[..7].copy_from_slice(b"\x7fELF\x01\x01\x01");
        let h16 =
            |x: &mut Vec<u8>, at: usize, v: u16| x[at..at + 2].copy_from_slice(&v.to_le_bytes());
        h16(&mut x, 16, 2);
        h16(&mut x, 18, 243);
        put(&mut x, 24, ENTRY);
        put(&mut x, 28, 52);
        put(&mut x, 32, 0x100);
        h16(&mut x, 42, 32);
        h16(&mut x, 44, 3);
        h16(&mut x, 46, 40);
        h16(&mut x, 48, 1);
        // (offset, address, file size, memory size, flags)
        let segs = [
            (0x180, TEXT, 4, 4, 5),
            (0, 0, empty_data.0, empty_data.1, 6),
            (0x184, EXTRA, 4, 4, 5),
        ];
        for (n, (off, addr, disk, mem, flags)) in segs.into_iter().enumerate() {
            let at = 52 + 32 * n;
            for (k, v) in [1, off, addr, addr, disk, mem, flags]
                .into_iter()
                .enumerate()
            {
                put(&mut x, at + 4 * k, v);
            }
        }
        // Section header for `.tailor`, matching the snippet segment.
        put(&mut x, 0x100 + 12, EXTRA);
        put(&mut x, 0x100 + 16, 0x184);
        put(&mut x, 0x100 + 20, 4);
        put(&mut x, 0x180, NOP);
        put(&mut x, 0x184, NOP);
        x
    }

    #[test]
    fn empty_load_segment_is_ignored_and_bad_ranges_are_named() -> Result<()> {
        let dir = std::env::temp_dir().join(format!("tailor-rv-load-{}", std::process::id()));
        fs::create_dir_all(&dir)?;
        let path = dir.join("a.elf");
        fs::write(&path, elf((0, 0)))?;
        let program = Program::load(&path)?;
        assert_eq!(program.code.len(), 2);
        // A non-empty segment at address 0 is still rejected, and the error
        // names the segment and range.
        fs::write(&path, elf((0, 4)))?;
        let err = Program::load(&path)
            .err()
            .context("loaded a segment outside RAM")?;
        assert!(
            err.to_string()
                .contains("load segment 1 (0x0..0x4) lies outside board RAM")
        );
        fs::remove_dir_all(&dir)?;
        Ok(())
    }
}
