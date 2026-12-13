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
            ensure!(
                addr == u32_at(x, i + 12) as usize
                    && addr >= TEXT as usize
                    && addr + mem <= RAM
                    && off + disk <= x.len()
                    && disk <= mem
                    && loaded.iter().all(|&(a, b)| addr + mem <= a || addr >= b),
                "invalid RV load range"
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
                    "data overlaps reserved memory"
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
    gcc.arg("-Wl,--start-group");
    if let Some(lib) = &config.libc {
        gcc.arg(lib);
    } else {
        gcc.arg("-lc");
    }
    gcc.args(["-lgcc", "-Wl,--end-group", "-o"]).arg(&elf);
    let output = gcc.output()?;
    fs::write(out.join("compile.log"), &output.stderr)?;
    ensure!(
        output.status.success(),
        "RV GCC failed; supply an RV32 {} ILP32 newlib archive if the installed sysroot uses compressed code or floating point; see {}/compile.log",
        config.march(),
        out.display()
    );
    Program::load(&elf)
}
