//! Bare-metal GCC frontend and address-stable ELF32 image. Keeping text addresses
//! fixed preserves return addresses, function pointers, switch tables and literals.
use super::flow::Analysis;
use anyhow::{Context, Result, bail, ensure};
use std::{collections::BTreeMap, fs, path::Path, process::Command, sync::OnceLock};
pub const EXTRA: u32 = 0x1000000;
pub const TEXT: u32 = 0x10000;
/// A single word replaces the site in place. Longer bodies need a branch
/// into appended text and another branch back to the original fallthrough.
pub fn replacement_fetches(words: usize) -> u64 {
    if words == 1 { 1 } else { words as u64 + 2 }
}

pub fn compile(input: &Path, out: &Path, timeout: u64) -> Result<Program> {
    let mut cmd = Command::new("timeout");
    cmd.args([&timeout.to_string(), "arm-none-eabi-gcc"]);
    cmd.args([
        "-std=gnu11",
        "-O2",
        "-marm",
        "-mcpu=arm7tdmi",
        "-fno-strict-aliasing",
        "-fwrapv",
        "-ffunction-sections",
        "-fdata-sections",
        "-nostartfiles",
        "-Wl,--gc-sections",
    ]);
    let runtime = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/runtime"));
    cmd.arg("-T")
        .arg(runtime.join("link.ld"))
        .arg(runtime.join("start.S"))
        .arg(runtime.join("board.c"));
    if input.is_dir() {
        let support = input
            .parent()
            .and_then(Path::parent)
            .context("expected Embench src directory")?
            .join("support");
        cmd.args(["-DWARMUP_HEAT=0", "-DGLOBAL_SCALE_FACTOR=1", "-I"])
            .arg(&support)
            .arg(support.join("main.c"))
            .arg(support.join("beebsc.c"));
        let mut paths = fs::read_dir(input)?
            .map(|e| e.map(|x| x.path()))
            .collect::<std::io::Result<Vec<_>>>()?;
        paths.sort();
        cmd.args(
            paths
                .iter()
                .filter(|p| p.extension().is_some_and(|x| x == "c")),
        );
    } else {
        cmd.arg(input);
    }
    // Preserve a per-application inventory of library members pulled into
    // the ELF. Separate linker arguments also work with spaces in paths.
    cmd.args(["-Xlinker", "-Map", "-Xlinker"])
        .arg(out.join("application.map"));
    let elf = out.join("application_original.elf");
    ensure!(
        cmd.args(["-lm", "-o"]).arg(&elf).status()?.success(),
        "GCC failed"
    );
    Program::load(&elf)
}
pub fn disasm(out: &Path) -> Result<()> {
    let result = Command::new("arm-none-eabi-objdump")
        .args(["-d", "-z", "application_rewritten.elf"])
        .current_dir(out)
        .output()?;
    ensure!(result.status.success(), "objdump failed");
    fs::write(out.join("application_rewritten.s"), result.stdout)?;
    Ok(())
}
pub struct Program {
    pub bytes: Vec<u8>,
    code: Vec<(u32, u32)>,
    analysis: OnceLock<Analysis>,
    pub text_len: usize,
    pub extra: Vec<u32>,
    pub segments: Vec<(usize, usize, usize)>,
    extra_header: usize,
    extra_section: usize,
}
fn word(x: &[u8], i: usize) -> u32 {
    u32::from_le_bytes(x[i..i + 4].try_into().unwrap())
}
fn put(x: &mut [u8], i: usize, v: u32) {
    x[i..i + 4].copy_from_slice(&v.to_le_bytes())
}
impl Program {
    pub fn code(&self) -> &[(u32, u32)] {
        &self.code
    }

    pub fn analysis(&self) -> &Analysis {
        self.analysis.get_or_init(|| Analysis::new(&self.code))
    }

    pub fn load(file: &Path) -> Result<Self> {
        let bytes = fs::read(file)?;
        let x = &bytes;
        ensure!(
            x.len() >= 52 && x.starts_with(b"\x7fELF\x01\x01") && word(x, 24) == TEXT,
            "expected isaopt ARM ELF"
        );
        let ph = word(x, 28) as usize;
        let sh = word(x, 32) as usize;
        let count = |i| u16::from_le_bytes([x[i], x[i + 1]]) as usize;
        ensure!(count(16) == 2 && count(18) == 40, "expected ARM executable");
        ensure!(
            sh + 40 * count(48) <= x.len()
                && ph + 32 * count(44) <= x.len()
                && count(48) > 1
                && count(46) == 40
                && count(42) == 32
        );
        let mut segments = vec![];
        let mut extra_header = 0;
        let mut ranges = vec![];
        let mut text_header = 0;
        for p in (ph..ph + 32 * count(44)).step_by(32) {
            if word(x, p) != 1 {
                continue;
            }
            let addr = word(x, p + 8);
            let off = word(x, p + 4) as usize;
            let len = word(x, p + 16) as usize;
            let mem = word(x, p + 20) as usize;
            let end = addr as usize + mem;
            ensure!(
                off + len <= x.len() && mem >= len && end <= 0x2000000 && word(x, p + 12) == addr,
                "invalid load segment"
            );
            if mem > 0 {
                ensure!(
                    addr >= TEXT && ranges.iter().all(|&(a, b)| end <= a || addr as usize >= b),
                    "overlapping load segments"
                );
                ranges.push((addr as usize, end));
            }
            match addr {
                EXTRA => {
                    ensure!(extra_header == 0);
                    extra_header = p;
                }
                TEXT => {
                    ensure!(text_header == 0);
                    text_header = p;
                }
                _ => ensure!(
                    word(x, p + 24) & 1 == 0 && end <= 0x700000,
                    "unexpected load segment"
                ),
            }
            segments.push((addr as usize, off, len))
        }
        ensure!(
            extra_header != 0 && text_header != 0 && word(x, sh + 52) == TEXT,
            "unexpected segment layout"
        );
        let mut extra_section = 0;
        let mut marks = BTreeMap::new();
        let text_len = word(x, sh + 60) as usize;
        let text_off = word(x, sh + 56) as usize;
        // Section mapping symbols drive the legality audit, while PT_LOAD
        // drives execution. Refuse layouts where those views could disagree.
        ensure!(
            text_off + text_len <= x.len()
                && text_len <= 0x700000
                && text_len.is_multiple_of(4)
                && word(x, sh + 48) & 6 == 6
                && word(x, text_header + 24) == 5
                && word(x, text_header + 4) as usize == text_off
                && word(x, text_header + 16) as usize >= text_len,
            "text and load segment disagree"
        );
        for s in (sh..sh + 40 * count(48)).step_by(40) {
            if word(x, s + 12) == EXTRA {
                ensure!(
                    extra_section == 0
                        && word(x, s + 16) == word(x, extra_header + 4)
                        && word(x, s + 20) == word(x, extra_header + 16)
                        && word(x, extra_header + 24) == 5,
                    "snippet section and load segment disagree"
                );
                extra_section = s
            } else {
                ensure!(
                    s == sh + 40 || word(x, s + 8) & 4 == 0,
                    "unrecognized executable section"
                )
            }
            if word(x, s + 4) != 2 {
                continue;
            }
            let strtab = word(x, s + 24) as usize;
            ensure!(strtab < count(48));
            let strings = word(x, sh + strtab * 40 + 16) as usize;
            let start = word(x, s + 16) as usize;
            let end = start + word(x, s + 20) as usize;
            ensure!(end <= x.len() && (end - start).is_multiple_of(16));
            for sym in (start..end).step_by(16) {
                if count(sym + 14) != 1 {
                    continue;
                }
                let n = strings + word(x, sym) as usize;
                if n + 2 >= x.len() || x[n] != b'$' || !matches!(x[n + 2], 0 | b'.') {
                    continue;
                }
                let pc = word(x, sym + 4);
                ensure!(
                    pc >= TEXT && pc <= TEXT + text_len as u32 && pc.is_multiple_of(4),
                    "misaligned mapping symbol"
                );
                match x[n + 1] {
                    b'a' => {
                        marks.insert(pc, true);
                    }
                    b'd' => {
                        marks.insert(pc, false);
                    }
                    b't' => bail!("Thumb code at {pc:x}"),
                    _ => {}
                }
            }
        }
        ensure!(
            marks.get(&TEXT) == Some(&true) && extra_section > 0,
            "missing ARM mapping symbols or .isaopt"
        );
        let mut code = vec![];
        let mut arm = false;
        for off in (0..text_len).step_by(4) {
            let pc = TEXT + off as u32;
            if let Some(&v) = marks.get(&pc) {
                arm = v
            }
            if arm {
                ensure!(off + 4 <= text_len);
                code.push((pc, word(x, text_off + off)))
            }
        }
        let mut extra = vec![];
        if word(x, extra_section + 8) & 4 == 4 {
            let off = word(x, extra_section + 16) as usize;
            let size = word(x, extra_section + 20) as usize;
            ensure!(size.is_multiple_of(4) && off + size <= x.len());
            for p in (off..off + size).step_by(4) {
                extra.push(word(x, p))
            }
        }
        Ok(Self {
            bytes,
            code,
            analysis: OnceLock::new(),
            text_len,
            segments,
            extra,
            extra_header,
            extra_section,
        })
    }
    fn patch_text(&self, patches: &[(u32, u32)]) -> Vec<u8> {
        let mut x = self.bytes.clone();
        let off = word(&x, word(&x, 32) as usize + 56) as usize;
        for &(pc, w) in patches {
            put(&mut x, off + (pc - TEXT) as usize, w)
        }
        x
    }
    pub fn patched(&self, patches: &[(u32, u32)], extra: &[u32]) -> Result<Vec<u8>> {
        let mut x = self.patch_text(patches);
        // Append after the symbol table. Page alignment preserves ELF congruence.
        let start = x.len().next_multiple_of(4096);
        x.resize(start, 0);
        let size = extra.len() * 4;
        ensure!(size <= 0x1000000, "translation exceeds branch range");
        for &w in extra {
            x.extend(w.to_le_bytes())
        }
        let p = self.extra_header;
        let s = self.extra_section;
        for i in [p + 4, s + 16] {
            put(&mut x, i, start as u32)
        }
        for i in [p + 16, p + 20, s + 20] {
            put(&mut x, i, size as u32)
        }
        put(&mut x, s + 8, 6);
        put(&mut x, s + 32, 4);
        Ok(x)
    }
}
