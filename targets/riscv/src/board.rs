//! Gate replay against the target's reference execution. The code filler
//! below is legal even when an instruction prefetch reads past the ELF.
use crate::{
    machine::Run,
    program::{NOP, Program, RAM},
};
use anyhow::{Context, Result, ensure};
use std::{fs, path::Path, time::Instant};
use tailor_core::{
    bdd::{Bdd, Id},
    pipeline,
};

pub fn measure(
    out: &Path,
    verilog: &Path,
    lib: &Path,
    elf: &Path,
    golden: &Run,
    bdd: &Bdd,
    legal: Id,
    limit: u64,
    end: Instant,
) -> Result<u64> {
    fs::create_dir_all(out)?;
    let program = Program::load(elf)?;
    program.validate(bdd, legal)?;
    ensure!(
        bdd.test(legal, NOP),
        "board requires a legal prefetch filler"
    );
    let mut instructions = NOP.to_le_bytes().repeat(RAM / 4);
    for (&pc, &word) in &program.code {
        instructions[pc as usize..pc as usize + 4].copy_from_slice(&word.to_le_bytes());
    }
    fs::write(out.join("instructions.bin"), instructions)?;
    fs::write(out.join("memory.bin"), program.initial)?;
    fs::write(out.join("ismon.v"), pipeline::legality(bdd, legal))?;
    let lib = lib.canonicalize()?;
    let lib = lib.to_str().context("non-UTF-8 Liberty path")?;
    ensure!(!lib.contains(['"', '\r', '\n']), "invalid Liberty path");
    fs::write(
        out.join("cells.ys"),
        format!(
            "read_liberty -ignore_miss_func -ignore_miss_dir \"{lib}\"\nwrite_verilog -noattr cells.v\n"
        ),
    )?;
    pipeline::run(out, "yosys", &["-Q", "-s", "cells.ys"], "cells.log", end)?;
    fs::copy(verilog, out.join("core.v"))?;
    fs::write(out.join("tb.sv"), include_str!("../ibex/tb.sv"))?;
    pipeline::run(
        out,
        "verilator",
        &[
            "--binary",
            "--timing",
            "-Wno-fatal",
            "-j",
            "4",
            "--top-module",
            "tailor_board",
            "tb.sv",
            "core.v",
            "cells.v",
            "ismon.v",
        ],
        "build.log",
        end,
    )?;
    pipeline::run(
        out,
        "obj_dir/Vtailor_board",
        &[&format!("+cycles={}", limit.saturating_mul(16))],
        "run.log",
        end,
    )?;
    let status = fs::read_to_string(out.join("status.txt"))?;
    let mut values = status.split_whitespace();
    let exit = u32::from_str_radix(values.next().context("missing gate exit status")?, 16)?;
    let cycles = values.next().context("missing gate cycle count")?.parse()?;
    ensure!(
        exit == golden.status,
        "gate exit status {exit:#x} differs from {:#x}",
        golden.status
    );
    ensure!(
        fs::read(out.join("uart.bin"))? == golden.stdout,
        "gate UART differs from reference execution"
    );
    let mem = fs::read(out.join("data.bin"))?;
    ensure!(
        mem == golden.data,
        "gate data memory differs at byte {:?}",
        mem.iter().zip(&golden.data).position(|(a, b)| a != b)
    );
    Ok(cycles)
}
