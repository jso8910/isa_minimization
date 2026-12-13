use super::{Binding, FILLER, LAUNCH, check_fetch, legality, run};
use crate::{
    arm,
    bdd::{Bdd, Id},
    program::{self, Program},
};
use anyhow::{Context, Result, ensure};
use std::{fmt::Write, fs, path::Path, time::Instant};
use tailor_core::remaining;

pub fn measure(
    binding: &Binding,
    dir: &Path,
    netlist: &Path,
    lib: &Path,
    elf: &Path,
    expected: &arm::Run,
    bdd: &Bdd,
    legal: Id,
    limit: u64,
    reuse: bool,
    end: Instant,
) -> Result<u64> {
    check_fetch(bdd, legal)?;
    fs::create_dir_all(dir)?;
    let testbench = Path::new(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/runtime/pipeline_tb.v"
    ));
    let paths = [netlist, lib, testbench];
    let source = legality(bdd, legal);
    let m = &binding.memory;
    let connected = format!(
        "{} dut(.{}(clk), .{}(rst), .{}(inst), .{}(pc), .{}(addr), \
        .{}(read_data), .{}(write_data), .{}(mode), .{}(rd), .{}(wr));\n",
        binding.module,
        binding.clock,
        binding.reset,
        binding.instruction,
        m.fetch_address,
        m.data_address,
        m.read_data,
        m.write_data,
        m.mode,
        m.read_enable,
        m.write_enable
    );
    let mut signature = Vec::new();
    for file in paths {
        let bytes = fs::read(file)?;
        signature.extend_from_slice(&bytes.len().to_le_bytes());
        signature.extend(bytes);
    }
    signature.extend_from_slice(connected.as_bytes());
    signature.extend_from_slice(source.as_bytes());
    let executable = dir.join("obj/Vtailor_pipeline_tb");
    let stamp = dir.join("build.inputs");
    let same_build = executable.is_file() && fs::read(&stamp).ok().as_deref() == Some(&signature);
    if !same_build {
        fs::write(&stamp, [])?;
        fs::write(dir.join("connected.vh"), connected)?;
        fs::write(dir.join("instruction_legal.v"), source)?;
        let lib = lib.canonicalize()?;
        let lib = lib.to_str().context("invalid library path")?;
        ensure!(!lib.contains(['"', '\n', '\r']), "unsupported Liberty path");
        run(
            dir,
            "yosys",
            &[
                "-Qq",
                "-p",
                &format!(
                    "read_liberty -ignore_miss_func -ignore_miss_dir \"{lib}\"; write_verilog -noattr cells.v"
                ),
            ],
            "cells.log",
            end,
        )?;
        let board = testbench.canonicalize()?;
        let model = netlist.canonicalize()?;
        run(
            dir,
            "verilator",
            &[
                "--binary",
                "--timing",
                "-j",
                "4",
                "-Wno-fatal",
                "--top-module",
                "tailor_pipeline_tb",
                "--Mdir",
                "obj",
                "-I.",
                &format!("-DTAILOR_FILLER=32'h{FILLER:08x}"),
                board.to_str().context("invalid board path")?,
                model.to_str().context("invalid netlist path")?,
                "cells.v",
                "instruction_legal.v",
            ],
            "build.log",
            end,
        )?;
        fs::write(&stamp, signature)?;
    }
    let p = Program::load(elf)?;
    let previous_image = fs::read(dir.join("image.mem")).ok();
    crate::rtl::write_image(dir, &p)?;
    let mut instructions = format!("@0\n1{LAUNCH:08x}\n");
    for (addr, word) in p.code().iter().copied().chain(
        p.extra
            .iter()
            .enumerate()
            .map(|(index, &word)| (program::EXTRA + index as u32 * 4, word)),
    ) {
        ensure!(
            bdd.test(legal, word),
            "illegal instruction {word:08x} at {addr:08x}"
        );
        writeln!(instructions, "@{:x}\n1{word:08x}", addr / 4)?;
    }
    let same_execution = if reuse && same_build {
        let equal = |name: &str, contents: &[u8]| {
            fs::read(dir.join(name)).is_ok_and(|data| data == contents)
        };
        previous_image.is_some_and(|image| equal("image.mem", &image))
            && equal("instructions.mem", instructions.as_bytes())
            && equal("expected.bin", &expected.data)
            && equal("uart.bin", &expected.stdout)
    } else {
        false
    };
    fs::write(dir.join("instructions.mem"), instructions)?;
    fs::write(dir.join("expected.bin"), &expected.data)?;
    let limit = expected
        .cycles
        .saturating_mul(32)
        .saturating_add(256)
        .min(limit)
        .min(i32::MAX as u64);
    let recorded = if same_execution {
        fs::read_to_string(dir.join("simulation.log"))
            .ok()
            .and_then(|log| result(&log, expected.status).ok().filter(|&n| n <= limit))
    } else {
        None
    };
    if let Some(cycles) = recorded {
        eprintln!(
            "Reusing pipeline measurement {cycles} clocks from {}",
            dir.display()
        );
        return Ok(cycles);
    }
    let log = run(
        dir,
        "./obj/Vtailor_pipeline_tb",
        &[
            "+IMAGE=image.mem",
            &format!("+DATA={}", 0xe00000 - expected.data.len()),
            &format!("+MAX_CYCLES={limit}"),
        ],
        "simulation.log",
        end,
    )?;
    let cycles = result(&log, expected.status)?;
    ensure!(
        fs::read(dir.join("uart.bin"))? == expected.stdout,
        "pipeline gate execution disagrees with reference in {}",
        dir.display()
    );
    // Check the deadline before reporting a complete simulation.
    remaining(end)?;
    Ok(cycles)
}

fn result(log: &str, status: u32) -> Result<u64> {
    let line = log
        .lines()
        .find_map(|l| l.strip_prefix("CYCLES="))
        .context("pipeline cycle result missing")?;
    let (cycles, actual) = line
        .split_once(" STATUS=")
        .context("malformed cycle result")?;
    ensure!(
        actual == format!("{status:08x}"),
        "pipeline returned unexpected exit code"
    );
    Ok(cycles.parse()?)
}

// The simulator sees load segments and instruction mapping, not ELF headers.
pub fn same_image(original: &Path, rewritten: &Path) -> Result<bool> {
    let (p, q) = (Program::load(original)?, Program::load(rewritten)?);
    let segments = |p: &Program| {
        p.segments
            .iter()
            .filter(|(_, _, len)| *len != 0)
            .map(|&(addr, off, len)| (addr, off, off + len))
            .collect::<Vec<_>>()
    };
    let (a, b) = (segments(&p), segments(&q));
    Ok(p.code() == q.code()
        && p.extra == q.extra
        && a.len() == b.len()
        && a.into_iter()
            .zip(b)
            .all(|((a, i, j), (b, k, l))| a == b && p.bytes[i..j] == q.bytes[k..l]))
}
