use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

use regex::Regex;

pub struct CycleConfig {
    pub core_dir: PathBuf,
    pub harness: PathBuf,
    pub netlist: Option<PathBuf>,
    pub stdcell_verilog: Option<PathBuf>,
    pub max_cycles: u64,
    pub halt_symbol: String,
}

pub struct CycleResult {
    pub baseline: u64,
    pub rewritten: u64,
    pub model: String,
}

impl CycleConfig {
    pub fn validate(&self) -> Result<(), String> {
        for path in [
            &self.harness,
            &self.core_dir.join("params.vh"),
            &self.core_dir.join("regfile.v"),
        ] {
            if !path.is_file() {
                return Err(format!(
                    "missing cycle simulation file {} (initialize the arm32_single_cycle submodule if needed)",
                    path.display()
                ));
            }
        }
        if self.stdcell_verilog.is_some() && self.netlist.is_none() {
            return Err("--cycle-stdcell requires --cycle-netlist".to_string());
        }
        if self.max_cycles == 0 || self.max_cycles > i32::MAX as u64 {
            return Err("--cycle-limit must be between 1 and 2147483647".to_string());
        }
        if let Some(netlist) = &self.netlist {
            let source = fs::read_to_string(netlist)
                .map_err(|err| format!("read cycle netlist {}: {err}", netlist.display()))?;
            for (direction, port) in [("input", "bulkAddrResult"), ("output", "pc")] {
                let pattern = format!(r"\b{}\s+\[\s*31\s*:\s*0\s*\]\s+{}\s*;", direction, port);
                if !Regex::new(&pattern).unwrap().is_match(&source) {
                    return Err(format!(
                        "cycle netlist {} needs a 32-bit {port} port; the current 8-bit synthesized core cannot run a linked ELF with full-address stack updates",
                        netlist.display()
                    ));
                }
            }
            let stdcell = self
                .stdcell_verilog
                .as_ref()
                .cloned()
                .unwrap_or_else(|| self.core_dir.join("NangateOpenCellLibrary.v"));
            if !stdcell.is_file() {
                return Err(format!(
                    "missing standard-cell Verilog {}",
                    stdcell.display()
                ));
            }
        }
        Ok(())
    }

    pub fn measure(
        &self,
        baseline_elf: &Path,
        final_elf: &Path,
        workdir: &Path,
    ) -> Result<CycleResult, String> {
        self.validate()?;
        let sim_dir = workdir.join("cycle-sim");
        fs::create_dir_all(&sim_dir)
            .map_err(|err| format!("create {}: {err}", sim_dir.display()))?;
        let params = fs::read_to_string(self.core_dir.join("params.vh"))
            .map_err(|err| format!("read params.vh: {err}"))?;
        if !params.contains("`define AWIDTH 8") {
            return Err("expected `define AWIDTH 8 in core params.vh".to_string());
        }
        fs::write(
            sim_dir.join("params.vh"),
            params.replace("`define AWIDTH 8", "`define AWIDTH 32"),
        )
        .map_err(|err| format!("write full-address params.vh: {err}"))?;
        eprintln!("Cycle profiling: compiling Verilog harness with Verilator...");
        self.compile(&sim_dir)?;
        eprintln!("Cycle profiling: running original ELF...");
        let baseline = self.run_elf(baseline_elf, &sim_dir, "baseline")?;
        eprintln!(
            "Cycle profiling: original ELF completed in {} cycles",
            baseline.0
        );
        eprintln!("Cycle profiling: running rewritten ELF...");
        let rewritten = self.run_elf(final_elf, &sim_dir, "rewritten")?;
        eprintln!(
            "Cycle profiling: rewritten ELF completed in {} cycles",
            rewritten.0
        );
        if baseline.1 != rewritten.1 {
            return Err(format!(
                "cycle simulations returned different r0 values: baseline {:#010x}, rewritten {:#010x}",
                baseline.1, rewritten.1
            ));
        }
        Ok(CycleResult {
            baseline: baseline.0,
            rewritten: rewritten.0,
            model: if self.netlist.is_some() {
                "provided optimized netlist"
            } else {
                "ARM32 RTL core"
            }
            .to_string(),
        })
    }

    fn compile(&self, sim_dir: &Path) -> Result<(), String> {
        let mut command = Command::new("verilator");
        command
            .args([
                "--binary",
                "--timing",
                "-j",
                "4",
                "-Wno-fatal",
                "--top-module",
                "arm32_cycle_tb",
                "--Mdir",
            ])
            .arg(sim_dir.join("obj_dir"))
            .arg(format!("-I{}", sim_dir.display()))
            .arg(format!("-I{}", self.core_dir.display()))
            .arg(&self.harness);
        if let Some(netlist) = &self.netlist {
            command.arg(netlist);
            command.arg(
                self.stdcell_verilog
                    .as_ref()
                    .cloned()
                    .unwrap_or_else(|| self.core_dir.join("NangateOpenCellLibrary.v")),
            );
            command.arg(self.core_dir.join("regfile.v"));
        } else {
            for file in [
                "core.v",
                "alu.v",
                "condition.v",
                "decode.v",
                "fetch.v",
                "nextPcLogic.v",
                "regfile.v",
                "rotate_and_shift.v",
            ] {
                let path = self.core_dir.join(file);
                if !path.is_file() {
                    return Err(format!("missing core Verilog {}", path.display()));
                }
                command.arg(path);
            }
        }
        run_checked(&mut command, "compile Verilog cycle harness")?;
        Ok(())
    }

    fn run_elf(&self, elf: &Path, sim_dir: &Path, name: &str) -> Result<(u64, u32), String> {
        let entry_text = String::from_utf8(run_checked(
            Command::new("arm-none-eabi-readelf").arg("-h").arg(elf),
            "read ELF header",
        )?)
        .map_err(|err| format!("decode ELF header: {err}"))?;
        let entry = entry_text
            .lines()
            .find_map(|line| {
                line.split_once("Entry point address:")
                    .map(|(_, value)| value.trim())
            })
            .and_then(parse_hex)
            .ok_or_else(|| format!("missing ELF entry in {}", elf.display()))?;
        let symbols = String::from_utf8(run_checked(
            Command::new("arm-none-eabi-nm").arg("-n").arg(elf),
            "read ELF symbols",
        )?)
        .map_err(|err| format!("decode ELF symbols: {err}"))?;
        let symbol = |name: &str| -> Option<u32> {
            symbols
                .lines()
                .filter_map(|line| {
                    let mut cols = line.split_whitespace();
                    let address = cols.next()?;
                    let _kind = cols.next()?;
                    (cols.next()? == name)
                        .then(|| u32::from_str_radix(address, 16).ok())
                        .flatten()
                })
                .next()
        };
        let halt = symbol(&self.halt_symbol).ok_or_else(|| {
            format!(
                "{} lacks cycle halt symbol {}",
                elf.display(),
                self.halt_symbol
            )
        })?;
        let end = symbol("_end").ok_or_else(|| format!("{} lacks _end", elf.display()))?;
        if end >= 0x100000
            || !(0x8000..0x100000).contains(&entry)
            || !(0x8000..0x100000).contains(&halt)
        {
            return Err(format!("{} exceeds 1 MiB cycle memory", elf.display()));
        }
        let image = sim_dir.join(format!("{name}.mem"));
        run_checked(
            Command::new("arm-none-eabi-objcopy")
                .args(["-O", "verilog", "--verilog-data-width", "1"])
                .arg(elf)
                .arg(&image),
            "convert ELF to cycle memory image",
        )?;
        validate_image(&image)?;
        let simulator = sim_dir.join("obj_dir/Varm32_cycle_tb");
        let output = run_checked(
            Command::new(simulator)
                .arg(format!("+IMAGE={}", image.display()))
                .arg(format!("+ENTRY={entry:08x}"))
                .arg(format!("+HALT={halt:08x}"))
                .arg(format!("+MAX_CYCLES={}", self.max_cycles)),
            "run Verilog cycle simulation",
        )?;
        let output =
            String::from_utf8(output).map_err(|err| format!("decode cycle result: {err}"))?;
        let line = output
            .lines()
            .find(|line| line.starts_with("CYCLES="))
            .ok_or_else(|| {
                format!(
                    "cycle simulation did not report a result for {}",
                    elf.display()
                )
            })?;
        let mut fields = line.split_whitespace();
        let cycles = fields
            .next()
            .and_then(|v| v.strip_prefix("CYCLES="))
            .and_then(|v| v.parse::<u64>().ok())
            .ok_or_else(|| format!("invalid cycle count: {line}"))?;
        let r0 = fields
            .next()
            .and_then(|v| v.strip_prefix("R0="))
            .and_then(|v| u32::from_str_radix(v, 16).ok())
            .ok_or_else(|| format!("invalid return value: {line}"))?;
        Ok((cycles, r0))
    }
}

fn parse_hex(value: &str) -> Option<u32> {
    u32::from_str_radix(value.strip_prefix("0x").unwrap_or(value), 16).ok()
}

fn validate_image(path: &Path) -> Result<(), String> {
    let content = fs::read_to_string(path).map_err(|err| format!("read memory image: {err}"))?;
    let mut address = 0_u32;
    for token in content.split_whitespace() {
        if let Some(hex) = token.strip_prefix('@') {
            address = u32::from_str_radix(hex, 16)
                .map_err(|err| format!("invalid image address {token}: {err}"))?;
        } else {
            if address >= 0x100000 {
                return Err(format!(
                    "memory image {} exceeds 1 MiB cycle memory",
                    path.display()
                ));
            }
            u8::from_str_radix(token, 16)
                .map_err(|err| format!("invalid image byte {token}: {err}"))?;
            address += 1;
        }
    }
    Ok(())
}

fn run_checked(command: &mut Command, context: &str) -> Result<Vec<u8>, String> {
    let output = command
        .output()
        .map_err(|err| format!("{context}: {err}"))?;
    if !output.status.success() {
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(format!(
            "{context} failed ({}):\n{stdout}\n{stderr}",
            output.status
        ));
    }
    Ok(output.stdout)
}
