//! Check for dangling mapped cells, including through state feedback. The
//! protected submodule is a deliberate root, even if a policy silences it.
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{
    collections::{HashMap, HashSet},
    fs,
    path::Path,
};

pub fn structural(path: &Path, module: &str, expect_protected: bool) -> Result<Value> {
    let mapped: Value = serde_json::from_slice(&fs::read(path)?)?;
    let top = &mapped["modules"][module];
    let protected = format!("{module}_tailor_protected");
    let frozen = mapped["modules"][&protected]["cells"].as_object();
    ensure!(
        !expect_protected || frozen.is_some(),
        "missing mapped control partition"
    );
    let cells = top["cells"].as_object().context("missing mapped cells")?;
    let mut drivers = HashMap::new();
    let ports = top["ports"].as_object().context("missing mapped ports")?;
    let mut work = vec![];
    let pins = |c: &Value, dir: &str| -> Vec<u64> {
        let Some(connections) = c["connections"].as_object() else {
            return vec![];
        };
        connections
            .iter()
            .filter(|(pin, _)| c["port_directions"][*pin] == dir)
            .flat_map(|(_, bits)| {
                bits.as_array()
                    .into_iter()
                    .flatten()
                    .filter_map(Value::as_u64)
            })
            .collect()
    };
    for p in ports.values().filter(|p| p["direction"] == "output") {
        work.extend(
            p["bits"]
                .as_array()
                .context("bad mapped port")?
                .iter()
                .filter_map(Value::as_u64),
        );
    }
    let mut reached = HashSet::new();
    let mut partitions = 0;
    for (name, cell) in cells {
        if cell["type"] == protected {
            partitions += 1;
            reached.insert(name);
            work.extend(pins(cell, "input"));
        }
        for bit in pins(cell, "output") {
            ensure!(
                drivers.insert(bit, name).is_none(),
                "multiple cell drivers on mapped wire {bit}"
            );
        }
    }
    while let Some(bit) = work.pop() {
        if let Some(&name) = drivers.get(&bit) {
            if reached.insert(name) {
                work.extend(pins(&cells[name], "input"));
            }
        }
    }
    let unreferenced: Vec<_> = cells
        .iter()
        .filter(|(n, c)| c["type"] != "$scopeinfo" && !reached.contains(n))
        .map(|(n, _)| n)
        .collect();
    ensure!(
        unreferenced.is_empty(),
        "unreferenced mapped cells: {:?}",
        unreferenced
    );
    Ok(json!({"outside_protected_cells":reached.len() - partitions,
        "protected_cells":frozen.map_or(0, |cells| cells.len()),
        "unreferenced_outside_protected_cells":unreferenced.len()}))
}
