use super::*;
// Port-level decode probes help distinguish ARM encodings from missing
// facilities. They are diagnostics and never weaken the equivalence miter.
impl Core {
    pub fn probes(&self) -> Result<String> {
        let ids: HashMap<_, _> = self
            .names
            .iter()
            .enumerate()
            .map(|(i, n)| (n.as_str(), i))
            .collect();
        // Only this optional diagnostic assumes the sample core's operand ports.
        for key in [
            "rst",
            "op_a[31]",
            "reg_b[31]",
            "op_c[31]",
            "op_d[31]",
            "wr_en_a",
            "wr_en_b",
            "pc[31]",
            "condition_fulfilled",
        ] {
            ensure!(
                ids.contains_key(key),
                "ARM port probe needs {key} on this core"
            )
        }
        let mut s =
            String::from("word name cond weA weB mem wr bulkLd bulkSt mode Ra Rb Rc Rd Wa Wb PC\n");
        for (name, w) in [
            ("mov", 0xe1a04002u32),
            ("add", 0xe0814002),
            ("adds", 0xe0914002),
            ("mul", 0xe0040392),
            ("mla", 0xe0241392),
            ("umull", 0xe0854392),
            ("smull", 0xe0c54392),
            ("umlal", 0xe0a54392),
            ("ldr", 0xe5914008),
            ("ldrb", 0xe5d14008),
            ("str", 0xe5814008),
            ("strb", 0xe5c14008),
            ("ldrh", 0xe1d140b8),
            ("strh", 0xe1c140b8),
            ("ldrsb", 0xe1d140d8),
            ("ldrsh", 0xe1d140f8),
            ("swp", 0xe1014092),
            ("ldm", 0xe8b10014),
            ("stm", 0xe8a10014),
            ("b", 0xea000002),
            ("bl", 0xeb000002),
            ("bx", 0xe12fff12),
            ("mov-pc", 0xe1a0f002),
        ] {
            let mut v = vec![0u32; ids.len()];
            v[1] = 1;
            v[ids["rst"]] = 1;
            for j in 0..32 {
                v[self.instruction[j]] = w >> j & 1;
                for (port, x) in [
                    ("op_a", 0x100u32),
                    ("reg_b", 0x300),
                    ("op_c", 0x200),
                    ("op_d", 0x400),
                ] {
                    v[ids[format!("{port}[{j}]").as_str()]] = x >> j & 1
                }
            }
            for g in self.gates.iter().filter(|g| g.state) {
                if g.outputs.len() == 2 {
                    v[g.outputs[1].0] = 1
                }
            }
            for &i in &self.order {
                let g = &self.gates[i];
                let index = g
                    .inputs
                    .iter()
                    .enumerate()
                    .fold(0, |x, (i, &n)| x | (v[n] << i));
                for &(n, t) in &g.outputs {
                    v[n] = (t >> index & 1) as u32
                }
            }
            write!(s, "{w:08x} {name}").unwrap();
            for key in [
                "condition_fulfilled",
                "wr_en_a",
                "wr_en_b",
                "mem_op",
                "we_data",
                "bulk_load_enable",
                "bulk_store_enable",
                "load_addressing_mode",
                "rd_addr_a",
                "rd_addr_b",
                "rd_addr_c",
                "rd_addr_d",
                "wr_addr_a",
                "wr_addr_b",
                "pc",
            ] {
                let value = if let Some(&id) = ids.get(key) {
                    v[id]
                } else {
                    (0..32)
                        .map(|j| {
                            ids.get(format!("{key}[{j}]").as_str())
                                .map_or(0, |&id| v[id] << j)
                        })
                        .sum()
                };
                write!(s, " {value:x}").unwrap()
            }
            s.push('\n')
        }
        Ok(s)
    }
}
