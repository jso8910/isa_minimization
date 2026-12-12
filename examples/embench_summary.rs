//! Export verified Embench metrics. Pass a root containing final, control and
//! frequency runs, or pass one full gate sweep with --full-only.
use anyhow::{Context, Result, ensure};
use serde_json::Value;
use std::{fs, path::Path};

fn read(path: &Path) -> Result<Value> {
    Ok(serde_json::from_slice(
        &fs::read(path).with_context(|| path.display().to_string())?,
    )?)
}
fn main() -> Result<()> {
    let mut args = std::env::args().skip(1);
    let root = args.next().unwrap_or_else(|| "bench-results".into());
    let full_only = match args.next().as_deref() {
        Some("--full-only") => true,
        None => false,
        Some(arg) => anyhow::bail!("unexpected argument {arg}"),
    };
    ensure!(args.next().is_none(), "too many arguments");
    let root = Path::new(&root);
    let modes: &[&str] = if full_only {
        &[""]
    } else {
        &["final", "control", "frequency"]
    };
    let full = root.join(modes[0]);
    let mut names = fs::read_dir(&full)?.collect::<Result<Vec<_>, _>>()?;
    names.retain(|d| d.path().is_dir());
    names.sort_by_key(|d| d.file_name());
    ensure!(names.len() == 19, "expected 19 Embench programs");
    print!(
        "benchmark,baseline_area,original_cycles,mapped_area,gate_cycles,static_words,estimated_area,estimated_cycles,candidates,searches,improvements,stoke_sites,seconds"
    );
    if full_only {
        println!();
    } else {
        println!(",control_area,control_cycles,frequency_area,frequency_cycles");
    }
    for d in names {
        let name = d.file_name();
        let mut rows = vec![];
        let mut baseline = None;
        for (index, mode) in modes.iter().enumerate() {
            let path = root.join(mode).join(&name);
            let checks = read(&path.join("verification.json"))?;
            for key in [
                "complete",
                "basis_certified",
                "hardware_proved",
                "software_checked",
            ] {
                ensure!(checks[key] == true, "missing {key} in {}", path.display());
            }
            let m = read(&path.join("metrics.json"))?;
            let sw = &m["software"];
            let cycles = sw["cycles"].as_u64().context("missing cycles")?;
            let original = sw["original_cycles"].as_u64().context("missing baseline")?;
            ensure!(sw["status"] == 0 && m["max_slowdown"] == 1.2 && cycles * 5 <= original * 6);
            ensure!(*baseline.get_or_insert(original) == original);
            if index == 0 {
                ensure!(
                    checks["gate_execution_checked"] == true
                        && m["gate_cycles"]["restricted"] == cycles
                        && m["gate_cycles"]["original"] == original
                );
            }
            rows.push(m);
        }
        let m = &rows[0];
        let history = read(&full.join(&name).join("searches.json"))?;
        let searches = history.as_array().context("missing search history")?;
        let better = searches
            .iter()
            .filter(|r| r["after"].as_f64() < r["before"].as_f64())
            .count();
        print!(
            "{},{},{},{},{},{},{:.3},{},{},{},{},{},{:.2}",
            name.to_string_lossy(),
            m["baseline_mapped_area"],
            m["gate_cycles"]["original"],
            m["hardware"]["mapped_area"],
            m["gate_cycles"]["restricted"],
            m["software"]["words"],
            m["estimated_mapped_area"].as_f64().unwrap(),
            m["estimated_cycles"],
            m["evaluated"],
            searches.len(),
            better,
            m["software"]["stoke_sites"],
            m["seconds"].as_f64().context("missing elapsed time")?,
        );
        if full_only {
            println!();
        } else {
            println!(
                ",{},{},{},{}",
                rows[1]["hardware"]["mapped_area"],
                rows[1]["software"]["cycles"],
                rows[2]["hardware"]["mapped_area"],
                rows[2]["software"]["cycles"]
            );
        }
    }
    Ok(())
}
