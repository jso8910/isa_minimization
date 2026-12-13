//! Check both physical instruction streams against the simulated newlib board.
//! A cached build is reusable only when every model input still matches.
use crate::{arm, program::Program, remaining};
use anyhow::{Context, Result, ensure};
use std::{fs, path::Path, process::Command, time::Instant};

fn checked(command: &mut Command, end: Instant, log: &Path) -> Result<String> {
    let result = Command::new("timeout")
        .arg(remaining(end)?.to_string())
        .arg(command.get_program())
        .args(command.get_args())
        .current_dir(command.get_current_dir().unwrap_or(Path::new(".")))
        .output()?;
    let report = format!(
        "{}{}",
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr)
    );
    fs::write(log, &report)?;
    ensure!(
        result.status.success(),
        "simulation command failed ({}) see {}",
        result.status,
        log.display()
    );
    Ok(report)
}
pub fn measure(
    dir: &Path,
    netlist: &Path,
    lib: &Path,
    elf: &Path,
    reference: &arm::Run,
    expected: u64,
    end: Instant,
) -> Result<u64> {
    fs::create_dir_all(dir)?;
    let stamp = dir.join("inputs");
    let exe = "obj/Varm32_cycle_tb";
    let runtime = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/runtime"));
    let rtl = Path::new(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/arm32/arm32_single_cycle"
    ));
    let script = runtime.join("model.sh");
    let mut inputs = Vec::new();
    for path in [
        netlist,
        lib,
        &script,
        &runtime.join("cycle_tb.v"),
        &rtl.join("params.vh"),
        &rtl.join("regfile.v"),
    ] {
        let bytes = fs::read(path).with_context(|| format!("read {}", path.display()))?;
        inputs.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
        inputs.extend(bytes);
    }
    if !dir.join(exe).is_file() || fs::read(&stamp).ok().as_ref() != Some(&inputs) {
        fs::write(&stamp, [])?;
        checked(
            Command::new("bash")
                .arg(&script)
                .arg(dir)
                .arg(netlist)
                .arg(lib)
                .arg(rtl),
            end,
            &dir.join("build.log"),
        )?;
        fs::write(stamp, inputs)?;
    }
    write_image(dir, &Program::load(elf)?)?;
    fs::write(dir.join("expected.bin"), &reference.data)?;
    let log = checked(
        Command::new(format!("./{exe}"))
            .current_dir(dir)
            .arg("+IMAGE=image.mem")
            .arg(format!("+DATA={}", 0xe00000 - reference.data.len()))
            .arg(format!(
                "+MAX_CYCLES={}",
                (expected + 16).min(i32::MAX as u64)
            )),
        end,
        &dir.join("simulation.log"),
    )?;
    let result = format!("CYCLES={expected} STATUS={:08x}", reference.status);
    ensure!(
        log.lines().any(|line| line == result)
            && fs::read(dir.join("uart.bin"))? == reference.stdout,
        "gate simulation disagrees with execution, expected {result}, see {}",
        dir.display()
    );
    Ok(expected)
}

// Both boards load the same linked bytes, including out-of-line snippets.
pub fn write_image(dir: &Path, program: &Program) -> Result<()> {
    use std::fmt::Write;
    let mut image = String::new();
    for &(addr, off, len) in &program.segments {
        if len == 0 {
            continue;
        }
        writeln!(image, "@{addr:x}")?;
        for b in &program.bytes[off..off + len] {
            writeln!(image, "{b:02x}")?;
        }
    }
    Ok(fs::write(dir.join("image.mem"), image)?)
}
