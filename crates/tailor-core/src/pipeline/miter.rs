//! Exact sequential fallback for edits whose differences reconverge or
//! whose safety depends on values abstracted by the taint proof.
use super::{
    Binding, formal_aig, legality,
    netlist::{Bit, Design, Edit, substitute},
    run,
};
use crate::bdd::{Bdd, Id};
use anyhow::{Result, bail, ensure};
use serde_json::json;
use std::{fs, path::Path, time::Instant};

pub fn certify(
    design: &Design,
    binding: &Binding,
    edits: &[Edit],
    bdd: &Bdd,
    legal: Id,
    dir: &Path,
    end: Instant,
) -> Result<()> {
    ensure!(legal != 0, "pipeline proof requires a nonempty policy");
    fs::create_dir_all(dir)?;
    design.validate_edits(edits)?;
    let mut models = design.raw.clone();
    let mut common = vec![];
    for name in binding
        .architectural_state
        .iter()
        .chain(&binding.protected_controls)
        .chain([
            &binding.memory.fetch_address,
            &binding.memory.read_enable,
            &binding.memory.write_enable,
            &binding.decode_valid,
        ])
    {
        common.extend(design.range(name)?);
    }
    let valid_index = common.len() - 1;
    if let Some(h) = &binding.handshake {
        common.extend(design.net(&h.fetch_request)?);
    }
    let alignment = if let Some(pc) = binding
        .handshake
        .as_ref()
        .and_then(|h| h.word_aligned_decode_pc.as_ref())
    {
        let index = common.len();
        common.extend(design.net(pc)?);
        format!(
            "if ({} && decode_valid) assume (a_observed[{}:{index}] == 2'b00);",
            binding.reset,
            index + 1
        )
    } else {
        String::new()
    };
    let decode_check = if binding
        .handshake
        .as_ref()
        .is_some_and(|h| h.legal_at_decode)
    {
        "assume(decode_legal);"
    } else {
        "assert(decode_legal);"
    };
    let mut address = design.net(&binding.memory.data_address)?;
    address.extend(design.net(&binding.memory.mode)?);
    let ports = [
        ("observed", common),
        ("address", address),
        ("store", design.net(&binding.memory.write_data)?),
        ("decode", design.net(&binding.decode_word)?),
        (
            "initial",
            design
                .cells
                .values()
                .filter(|cell| cell.state())
                .flat_map(|cell| cell.pin("Q").iter().copied())
                .collect(),
        ),
    ];
    let top = &mut models["modules"][&design.module];
    let mut declarations = String::new();
    let inputs = design
        .input_ports
        .iter()
        .map(|(name, width)| format!("input [{}:0] {name}", width - 1))
        .collect::<Vec<_>>()
        .join(", ");
    let mut connections = design
        .input_ports
        .iter()
        .map(|(name, _)| format!(".{name}({name})"))
        .collect::<Vec<_>>()
        .join(", ");
    let fetch_port = binding.handshake.as_ref().map_or(String::new(), |h| {
        format!(", .{}(fetch_request)", h.fetch_request)
    });
    let (queue, assumptions) = binding.assumptions("fetch_request", "read_enable || write_enable");
    let mut a = connections.clone();
    for (name, bits) in ports {
        let port = format!("tailor_miter_{name}");
        ensure!(
            !bits.is_empty() && top["netnames"].get(&port).is_none(),
            "cannot export pipeline miter tap {port}"
        );
        let width = bits.len();
        let bits = bits
            .into_iter()
            .map(|b| match b {
                Bit::Net(net) => Ok(json!(net)),
                Bit::Zero => Ok(json!("0")),
                Bit::One => Ok(json!("1")),
                Bit::Undef => bail!("undefined pipeline miter tap"),
            })
            .collect::<Result<Vec<_>>>()?;
        top["ports"][&port] = json!({"direction":"output","bits":bits});
        top["netnames"][&port] = json!({"hide_name":0,"bits":bits,"attributes":{}});
        declarations += &format!("wire [{}:0] a_{name}, b_{name};\n", width - 1);
        a += &format!(", .{port}(a_{name})");
        connections += &format!(", .{port}(b_{name})");
    }
    let mut revised = models.clone();
    substitute(&mut revised, &design.module, edits, false)?;
    let modules = models["modules"].as_object_mut().unwrap();
    let mut a_core = modules.remove(&design.module).unwrap();
    let mut b_core = revised["modules"][&design.module].take();
    for core in [&mut a_core, &mut b_core] {
        if let Some(attributes) = core["attributes"].as_object_mut() {
            attributes.remove("top");
        }
    }
    modules.insert("tailor_reference".into(), a_core);
    modules.insert("tailor_variant".into(), b_core);
    crate::write(&dir.join("miter.json"), &models)?;

    // Compare values using the same memory contract as the taint proof.
    // Matching the initial flop values includes state without reset.
    fs::write(
        dir.join("miter.sv"),
        format!(
            "module tailor_miter({inputs});
             {declarations}
             wire read_enable, write_enable, decode_valid, fetch_legal, decode_legal, fetch_request;
             tailor_reference a({a}, .{rd}(read_enable), .{wr}(write_enable){fetch_port});
             tailor_variant b({connections});
             instruction_legal fetch({insn}, fetch_legal);
             instruction_legal decode(a_decode, decode_legal);
             assign decode_valid = a_observed[{valid_index}];
             {queue}
             reg past = 0;
             always @(posedge {clk}) begin
                 past <= 1;
                 if (!past) begin
                     assume(!{rst});
                     assume(a_initial == b_initial);
                 end
                 {assumptions}
                 {alignment}
                 if ({rst}) begin
                     assert(a_observed == b_observed);
                     if (decode_valid) begin
                         {decode_check}
                         assert(a_decode == b_decode);
                     end
                     if (read_enable || write_enable) assert(a_address == b_address);
                     if (write_enable) assert(a_store == b_store);
                 end
             end
             endmodule
             {monitor}",
            insn = binding.instruction,
            clk = binding.clock,
            rst = binding.reset,
            rd = binding.memory.read_enable,
            wr = binding.memory.write_enable,
            monitor = legality(bdd, legal),
        ),
    )?;
    formal_aig(
        dir,
        "read_json miter.json\nread_verilog -formal -sv miter.sv",
        "tailor_miter",
        end,
    )?;
    let report = run(
        dir,
        "abc",
        &["-c", "read_aiger sequential.aig; fold; pdr"],
        "proof.log",
        end,
    )?;
    ensure!(
        report.contains("Property proved.") && !report.contains("was asserted"),
        "pipeline miter did not prove equivalence, see {}/proof.log",
        dir.display()
    );
    Ok(())
}
