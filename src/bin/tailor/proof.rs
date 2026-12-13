//! Re-read both Verilog designs in Yosys. Cut *only* identical state cells,
//! exposing every state input, including clock, latch enable and reset.
use crate::bdd::{Bdd, Id, Node};
use crate::hardware::Binding;
use anyhow::{Context, Result, ensure};
use isa_minimization::parser::{Expr, StatementKind, parse_netlist_source};
use std::{fmt::Write, fs, path::Path, process::Command};

fn cut(binding: &Binding, src: &str, name: &str) -> Result<(String, Vec<String>)> {
    let parsed = parse_netlist_source(src)?;
    ensure!(
        parsed.netlist.name == binding.module,
        "missing module {}",
        binding.module
    );
    let mut state = vec![];
    let mut cuts = vec![];
    let (mut ni, mut no) = (0, 0);
    for stmt in parsed.statements {
        let StatementKind::Instance { name, pins } = stmt.kind else {
            continue;
        };
        let instance = &parsed.netlist.instances[&name];
        let Some(output_pins) = binding.state_outputs.get(&instance.cell_type) else {
            continue;
        };
        state.push(stmt.text.trim().to_owned());
        let mut equations = String::new();
        for pin in pins {
            let is_output = output_pins.contains(&pin.name);
            match &instance.connections[&pin.name] {
                Some(Expr::Net(net)) if is_output => {
                    writeln!(equations, "assign {net} = current[{ni}];")?;
                    ni += 1;
                }
                Some(Expr::Net(net) | Expr::Const(net)) if !is_output => {
                    writeln!(equations, "assign future[{no}] = {net};")?;
                    no += 1;
                }
                None if is_output => (),
                _ => anyhow::bail!("unsupported state connection {name}.{}", pin.name),
            }
        }
        cuts.push((stmt.offset..stmt.offset + stmt.text.len(), equations));
    }
    let mut comb = src.to_owned();
    for (span, equations) in cuts.into_iter().rev() {
        comb.replace_range(span, &equations);
    }
    let start = parsed.module_name_offset;
    comb.replace_range(start..start + binding.module.len(), name);
    let (head, body) = comb.split_once(");").context("module")?;
    ensure!(
        (ni == 0 && no == 0 && state.is_empty()) || (ni > 0 && no > 0),
        "invalid state boundary"
    );
    let ports = if ni == 0 {
        ", legal); output legal;".into()
    } else {
        format!(
            ", current, future, legal); output legal; input [{}:0] current; output [{}:0] future;",
            ni - 1,
            no - 1
        )
    };
    Ok((format!("{head}{ports}\n{body}"), state))
}
/// A standalone checker for the fetch environment. It is not synthesized
/// into the core or included in either area measurement.
pub fn monitor(b: &Bdd, legal: Id) -> String {
    let logic = legal_logic(b, legal, "inst");
    format!("module instruction_legal(input [31:0] inst, output legal);\n{logic}endmodule\n")
}
fn legal_logic(b: &Bdd, id: Id, port: &str) -> String {
    // Number by traversal, independent of which other BDDs happened to be
    // created during search. A fresh verification run can reproduce the file.
    let mut lines = "wire valid0 = 0; wire valid1 = 1;\n".to_string();
    let mut ids = std::collections::HashMap::from([(0, 0), (1, 1)]);
    fn visit(
        b: &Bdd,
        id: Id,
        ids: &mut std::collections::HashMap<Id, usize>,
        lines: &mut String,
        port: &str,
    ) -> usize {
        if let Some(&i) = ids.get(&id) {
            return i;
        }
        let Node(i, l, h) = b.nodes[id as usize];
        let l = visit(b, l, ids, lines, port);
        let h = visit(b, h, ids, lines, port);
        let n = ids.len();
        ids.insert(id, n);
        writeln!(
            lines,
            "wire valid{n} = {port}[{}] ? valid{h} : valid{l};",
            i - 1
        )
        .unwrap();
        n
    }
    let root = visit(b, id, &mut ids, &mut lines, port);
    writeln!(lines, "assign legal = valid{root};").unwrap();
    lines
}
fn yosys(out: &Path, tag: &str, script: &str, timeout: u64) -> Result<String> {
    let ys = format!("{tag}.ys");
    fs::write(out.join(&ys), script)?;
    let log = fs::File::create(out.join(format!("{tag}.log")))?;
    let status = Command::new("timeout")
        .args([&timeout.to_string(), "yosys", "-Q", "-s", &ys])
        .current_dir(out)
        .stdout(log.try_clone()?)
        .stderr(log)
        .status()?;
    ensure!(
        status.success(),
        "{tag} failed ({status}), see {}/{tag}.log",
        out.display()
    );
    Ok(fs::read_to_string(out.join(format!("{tag}.log")))?)
}
pub fn prove(
    binding: &Binding,
    out: &Path,
    b: &Bdd,
    legal: Id,
    orig: &Path,
    lib: &Path,
    timeout: u64,
) -> Result<()> {
    let (a, x) = cut(binding, &fs::read_to_string(orig)?, "gold")?;
    let (c, y) = cut(
        binding,
        &fs::read_to_string(out.join("core_specialized.v"))?,
        "gate",
    )?;
    ensure!(x == y, "state cells changed");
    // Add the legality signal to both sides. The miter's gold output provides
    // the SAT assumption without hiding discrepancies in any original output.
    let inject = |s: String| {
        s.replace(
            "endmodule",
            &format!("{}endmodule", legal_logic(b, legal, &binding.instruction)),
        )
    };
    fs::write(out.join("miter.v"), inject(a) + inject(c).as_str())?;
    let script = format!(
        "read_liberty -ignore_miss_func \"{}\"\nread_verilog miter.v\nmiter -equiv -make_outputs -flatten gold gate compare\nhierarchy -top compare\nopt -full\ncheck -assert\nsat -verify -set gold_legal 1 -prove trigger 0 -show in_{} compare\n",
        lib.canonicalize()?.display(),
        binding.instruction
    );
    let log = yosys(out, "proof", &script, timeout)?;
    ensure!(log.contains("SUCCESS!"), "no equivalence proof");
    Ok(())
}
pub fn synth(
    binding: &Binding,
    out: &Path,
    src: &Path,
    lib: &Path,
    tag: &str,
    timeout: u64,
) -> Result<f64> {
    let lib = lib.canonicalize()?;
    let l = lib.display();
    let top = &binding.module;
    let states = binding
        .state_outputs
        .keys()
        .cloned()
        .collect::<Vec<_>>()
        .join(" ");
    let keep = if states.is_empty() {
        String::new()
    } else {
        format!("blackbox {states}\n")
    };
    let script = format!(
        "read_liberty -ignore_miss_func \"{l}\"\n{keep}read_verilog \"{}\"\nhierarchy -check -top {top}\nflatten\nopt\ncheck -assert\ntechmap\nopt\nabc -fast -exe abc -liberty \"{l}\"\nclean\nstat -liberty \"{l}\"\nwrite_verilog -noattr -noexpr {tag}.v\n",
        src.canonicalize()?.display()
    );
    let log = yosys(out, tag, &script, timeout)?;
    Ok(log
        .lines()
        .find(|l| l.contains("Chip area for module"))
        .context("area missing")?
        .split_whitespace()
        .last()
        .unwrap()
        .parse()?)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;
    #[test]
    fn configurable_state_cut_and_stable_monitor() -> Result<()> {
        let binding = Binding {
            module: "other_core".into(),
            instruction: "insn".into(),
            state_outputs: BTreeMap::from([("FF".into(), vec!["Q".into()])]),
        };
        binding.check()?;
        let v = "module other_core(insn,clk,y);\ninput [31:0] insn; input clk; output y;\n FF u(.C(clk),.D(insn[2]),.Q(y));\nendmodule";
        let (new, cells) = cut(&binding, v, "gold")?;
        assert_eq!(cells.len(), 1);
        assert!(new.contains("future[1] = insn[2]"));
        assert!(new.contains("y = current[0]"));
        assert!(new.contains("module gold("));
        let mut a = Bdd::new();
        let mut b = Bdd::new();
        b.bit(29);
        let a_root = a.cube(6, 4);
        let b_root = b.cube(6, 4);
        assert_eq!(monitor(&a, a_root), monitor(&b, b_root));
        assert!(legal_logic(&a, a_root, &binding.instruction).contains("insn[2]"));
        Ok(())
    }
}
