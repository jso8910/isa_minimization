use std::{
    collections::{BTreeMap, HashMap, HashSet},
    fs, io,
    path::{Path, PathBuf},
};

use isa_minimization::{
    isa_optimization::ISACandidate,
    isa_specification::{ArchitecturalRegister, DecodedInstruction},
    program_rewrite::LabelAllocator,
};
use regex::Regex;

const SCRATCH_ROOT: &str = "examples/arm32/scratch_replacements";
const TEMP_MARKER_PREFIX: &str = "__scratch_t";
const TEMP_MARKER_SUFFIX: &str = "__";

#[derive(Debug, Clone)]
pub struct ScratchReplacementProcessor {
    catalog: TemplateCatalog,
}

#[derive(Debug, Clone, Copy)]
struct TemplateAlternative {
    path: &'static str,
    preserves_nzcv: bool,
}

impl ScratchReplacementProcessor {
    pub fn load_default() -> io::Result<Self> {
        Self::load(default_template_root())
    }

    pub fn load(root: impl Into<PathBuf>) -> io::Result<Self> {
        Ok(Self {
            catalog: TemplateCatalog::load(root.into())?,
        })
    }

    pub fn replacement(
        &self,
        instruction: &DecodedInstruction,
        scratchable_regs: &HashSet<ArchitecturalRegister>,
        candidate: &ISACandidate,
        labels: &mut LabelAllocator,
    ) -> Option<String> {
        let cond = Cond::from_bits(field_u8(instruction, "cond")?)?;
        let body = match (instruction.name.as_str(), instruction.form.name.as_str()) {
            ("multiply_ops_mul", "base") => {
                self.rewrite_mul(instruction, scratchable_regs, labels)?
            }
            ("multiply_ops_mull", "base") => self.rewrite_mull(instruction, scratchable_regs)?,
            ("block_load_ops", "base") => {
                self.rewrite_block_transfer(instruction, scratchable_regs, true)?
            }
            ("block_store_ops", "base") => {
                self.rewrite_block_transfer(instruction, scratchable_regs, false)?
            }
            _ if instruction
                .form
                .name
                .ends_with("_register_shifted_register") =>
            {
                self.rewrite_dproc_rsr(instruction, scratchable_regs, candidate, labels)?
            }
            _ => return None,
        };

        let body = body.trim();
        if body.is_empty() {
            return Some("@ scratch replacement: dead instruction removed".to_string());
        }

        Some(self.wrap_predicated(cond, body, labels)?.trim().to_string())
    }

    pub fn template_count(&self) -> usize {
        self.catalog.templates.len()
    }

    pub fn template_metadata(&self, relative_path: &str) -> Option<&BTreeMap<String, String>> {
        self.catalog
            .templates
            .get(&normalize_template_key(relative_path))
            .map(|template| &template.metadata)
    }

    fn rewrite_mul(
        &self,
        instruction: &DecodedInstruction,
        scratchable_regs: &HashSet<ArchitecturalRegister>,
        labels: &mut LabelAllocator,
    ) -> Option<String> {
        let rd = field_u8(instruction, "rd_addr")?;
        let rn = field_u8(instruction, "rn_addr")?;
        let rm = field_u8(instruction, "rm_addr")?;
        let rs = field_u8(instruction, "rs_addr")?;
        let accumulate = field_bool(instruction, "do_mul_accum")?;
        let set_flags = field_bool(instruction, "set_flags")?;
        let flags_live = flags_live(scratchable_regs);

        if rd == 15 || rn == 15 || rm == 15 || rs == 15 {
            return None;
        }

        if scratchable_gpr(scratchable_regs, rd) && (!set_flags || nz_dead(scratchable_regs)) {
            return Some(String::new());
        }

        let mut forbidden = HashSet::from([rd, rm, rs]);
        if accumulate {
            forbidden.insert(rn);
        }

        if accumulate {
            // A distinct destination can hold the product until the accumulator is added.
            // This form needs no free register, which matters in register-dense code.
            if rd != rn && rd != rm && rd != rs {
                let mut program = ScratchProgram::new();
                let mut bindings = Bindings::new();
                bindings.insert("rd", reg_name(rd));
                bindings.insert("rn", reg_name(rn));
                bindings.insert("rm", reg_name(rm));
                bindings.insert("rs", reg_name(rs));
                bindings.insert("mul", "mul");
                program.append_rendered(self.catalog.render(
                    "mul/mla_via_mul_add_inplace_preserve_nzcv.s.tmpl",
                    &bindings,
                )?)?;
                if set_flags && flags_live {
                    self.append_mul32_flag_suffix(&mut program, rd)?;
                }
                if let Some(rendered) = program.finish(scratchable_regs, &forbidden) {
                    return Some(rendered);
                }
            }

            let alternatives = if flags_live {
                vec![TemplateAlternative {
                    path: "mul/mla_via_mul_add_preserve_nzcv.s.tmpl",
                    preserves_nzcv: true,
                }]
            } else {
                vec![
                    TemplateAlternative {
                        path: "mul/mla_via_mul_add_clobber_nzcv.s.tmpl",
                        preserves_nzcv: false,
                    },
                    TemplateAlternative {
                        path: "mul/mla_via_mul_add_preserve_nzcv.s.tmpl",
                        preserves_nzcv: true,
                    },
                ]
            };

            for alternative in alternatives {
                let Some(rendered) = self.render_mla_alternative(
                    alternative,
                    rd,
                    rn,
                    rm,
                    rs,
                    set_flags && flags_live,
                    scratchable_regs,
                    &forbidden,
                ) else {
                    continue;
                };
                return Some(rendered);
            }
            None
        } else {
            if flags_live {
                let mut program = ScratchProgram::new();
                self.append_mul_unrolled32(&mut program, rd, rm, rs)?;
                if set_flags {
                    self.append_mul32_flag_suffix(&mut program, rd)?;
                }
                return program.finish(scratchable_regs, &forbidden);
            }

            let mut program = ScratchProgram::new();
            self.append_mul_loop(&mut program, rd, rm, rs, labels.fresh("scratch_mul_loop"))?;
            if let Some(rendered) = program.finish(scratchable_regs, &forbidden) {
                return Some(rendered);
            }

            let mut program = ScratchProgram::new();
            self.append_mul_unrolled32(&mut program, rd, rm, rs)?;
            program.finish(scratchable_regs, &forbidden)
        }
    }

    fn render_mla_alternative(
        &self,
        alternative: TemplateAlternative,
        rd: u8,
        rn: u8,
        rm: u8,
        rs: u8,
        append_live_flag_suffix: bool,
        scratchable_regs: &HashSet<ArchitecturalRegister>,
        forbidden: &HashSet<u8>,
    ) -> Option<String> {
        let _ = alternative.preserves_nzcv;
        let mut program = ScratchProgram::new();
        let t0 = program.new_temp();
        let mut bindings = Bindings::new();
        bindings.insert("rd", reg_name(rd));
        bindings.insert("rn", reg_name(rn));
        bindings.insert("rm", reg_name(rm));
        bindings.insert("rs", reg_name(rs));
        bindings.insert("mul", "mul");
        bindings.insert_temp("t0", t0);
        program.append_rendered(self.catalog.render(alternative.path, &bindings)?)?;

        if append_live_flag_suffix {
            self.append_mul32_flag_suffix(&mut program, rd)?;
        }

        program.finish(scratchable_regs, forbidden)
    }

    fn rewrite_mull(
        &self,
        instruction: &DecodedInstruction,
        scratchable_regs: &HashSet<ArchitecturalRegister>,
    ) -> Option<String> {
        let rdhi = field_u8(instruction, "rdhi_addr")?;
        let rdlo = field_u8(instruction, "rdlo_addr")?;
        let rm = field_u8(instruction, "rm_addr")?;
        let rs = field_u8(instruction, "rn_addr")?;
        let unsigned = !field_bool(instruction, "is_unsigned_mul")?;
        let accumulate = field_bool(instruction, "do_mul_accum")?;
        let set_flags = field_bool(instruction, "set_flags")?;
        let flags_live = flags_live(scratchable_regs);

        if [rdhi, rdlo, rm, rs].into_iter().any(|reg| reg == 15)
            || rdhi == rdlo
            || rdhi == rm
            || rdlo == rm
        {
            return None;
        }

        if scratchable_gpr(scratchable_regs, rdhi)
            && scratchable_gpr(scratchable_regs, rdlo)
            && (!set_flags || nz_dead(scratchable_regs))
        {
            return Some(String::new());
        }

        let forbidden = HashSet::from([rdhi, rdlo, rm, rs]);
        let alternatives = self
            .mull_template_candidates(unsigned, accumulate, flags_live)
            .into_iter()
            .filter_map(|alternative| {
                self.mull_program(alternative, rdlo, rdhi, rm, rs, set_flags && flags_live)
            })
            .collect::<Vec<_>>();
        ScratchProgram::finish_alternatives_with_stack_spills(
            &alternatives,
            scratchable_regs,
            &forbidden,
        )
    }

    fn mull_template_candidates(
        &self,
        unsigned: bool,
        accumulate: bool,
        require_nzcv_preserve: bool,
    ) -> Vec<TemplateAlternative> {
        let preserve = match (unsigned, accumulate) {
            (true, false) => "mull/umull_via_mul16_preserve_nzcv.s.tmpl",
            (false, false) => "mull/smull_via_umull_signfix_preserve_nzcv.s.tmpl",
            (true, true) => "mull/umlal_via_umull_add64_preserve_nzcv.s.tmpl",
            (false, true) => "mull/smlal_via_smull_add64_preserve_nzcv.s.tmpl",
        };
        if require_nzcv_preserve {
            return vec![TemplateAlternative {
                path: preserve,
                preserves_nzcv: true,
            }];
        }

        let clobber = match (unsigned, accumulate) {
            (true, false) => "mull/umull_via_mul16_clobber_nzcv.s.tmpl",
            (false, false) => "mull/smull_via_umull_signfix_clobber_nzcv.s.tmpl",
            (true, true) => "mull/umlal_via_umull_add64_clobber_nzcv.s.tmpl",
            (false, true) => "mull/smlal_via_smull_add64_clobber_nzcv.s.tmpl",
        };
        vec![
            TemplateAlternative {
                path: clobber,
                preserves_nzcv: false,
            },
            TemplateAlternative {
                path: preserve,
                preserves_nzcv: true,
            },
        ]
    }

    fn mull_program(
        &self,
        alternative: TemplateAlternative,
        rdlo: u8,
        rdhi: u8,
        rm: u8,
        rs: u8,
        append_live_flag_suffix: bool,
    ) -> Option<ScratchProgram> {
        if append_live_flag_suffix && !alternative.preserves_nzcv {
            return None;
        }

        let mut program = ScratchProgram::new();
        let mut bindings = Bindings::new();
        bindings.insert("rdlo", reg_name(rdlo));
        bindings.insert("rdhi", reg_name(rdhi));
        bindings.insert("rm", reg_name(rm));
        bindings.insert("rs", reg_name(rs));
        bindings.insert("mul", "mul");
        bindings.insert("umull", "umull");
        bindings.insert("smull", "smull");
        for temp_name in self.catalog.template_temp_names(alternative.path)? {
            bindings.insert_temp(temp_name, program.new_temp());
        }
        program.append_rendered(self.catalog.render(alternative.path, &bindings)?)?;

        if append_live_flag_suffix {
            self.append_mull64_flag_suffix(&mut program, rdlo, rdhi)?;
        }

        Some(program)
    }

    fn rewrite_dproc_rsr(
        &self,
        instruction: &DecodedInstruction,
        scratchable_regs: &HashSet<ArchitecturalRegister>,
        candidate: &ISACandidate,
        labels: &mut LabelAllocator,
    ) -> Option<String> {
        let rd = field_u8(instruction, "rd_addr")?;
        let rn = field_u8(instruction, "rn_addr")?;
        let rm = field_u8(instruction, "rm_addr")?;
        let rs = field_u8(instruction, "rs_addr")?;
        let shift = ShiftKind::from_bits(field_u8(instruction, "op2_shift_type")?)?;
        let op = DprocOp::from_form_name(&instruction.form.name)?;
        let set_flags = instruction_sets_flags(instruction, &op);
        let flags_live = flags_live(scratchable_regs);

        if [rd, rn, rm, rs].into_iter().any(|reg| reg == 15) {
            return None;
        }

        let mut forbidden = HashSet::from([rd, rm, rs]);
        if op.uses_rn() {
            forbidden.insert(rn);
        }

        if op.is_test() {
            if flags_dead(scratchable_regs) {
                return Some(String::new());
            }

            if op.has_exact_arithmetic_flags() {
                return self.rewrite_dproc_rsr_via_materialized_operand(
                    scratchable_regs,
                    candidate,
                    &forbidden,
                    op,
                    rd,
                    rn,
                    rm,
                    rs,
                    shift,
                    true,
                    true,
                );
            }

            return self.rewrite_dproc_logical_s_rsr(
                scratchable_regs,
                &forbidden,
                labels,
                op,
                rd,
                rn,
                rm,
                rs,
                shift,
            );
        }

        if scratchable_gpr(scratchable_regs, rd) && (!set_flags || flags_dead(scratchable_regs)) {
            return Some(String::new());
        }

        if set_flags && flags_live && !op.has_exact_arithmetic_flags() {
            return self.rewrite_dproc_logical_s_rsr(
                scratchable_regs,
                &forbidden,
                labels,
                op,
                rd,
                rn,
                rm,
                rs,
                shift,
            );
        }

        let final_sets_flags = set_flags && flags_live && op.has_exact_arithmetic_flags();
        let flags_must_survive_to_final = flags_live || op.reads_carry();

        if op.is_move() {
            let mut program = ScratchProgram::new();
            self.append_variable_shift(
                &mut program,
                candidate,
                shift,
                rm,
                rs,
                &op.result_line(rd, rn, temp_marker_placeholder(0), false)?,
                flags_must_survive_to_final,
            )?;
            return program.finish_with_stack_spills(scratchable_regs, &forbidden);
        }

        self.rewrite_dproc_rsr_via_materialized_operand(
            scratchable_regs,
            candidate,
            &forbidden,
            op,
            rd,
            rn,
            rm,
            rs,
            shift,
            final_sets_flags,
            flags_must_survive_to_final || final_sets_flags,
        )
    }

    fn rewrite_dproc_rsr_via_materialized_operand(
        &self,
        scratchable_regs: &HashSet<ArchitecturalRegister>,
        candidate: &ISACandidate,
        forbidden: &HashSet<u8>,
        op: DprocOp,
        rd: u8,
        rn: u8,
        rm: u8,
        rs: u8,
        shift: ShiftKind,
        final_sets_flags: bool,
        preserve_materialization_flags: bool,
    ) -> Option<String> {
        let mut program = ScratchProgram::new();
        let result_line = op.result_line(rd, rn, temp_marker_placeholder(0), final_sets_flags)?;
        self.append_variable_shift(
            &mut program,
            candidate,
            shift,
            rm,
            rs,
            &result_line,
            preserve_materialization_flags,
        )?;
        program.finish_with_stack_spills(scratchable_regs, forbidden)
    }

    fn rewrite_dproc_logical_s_rsr(
        &self,
        scratchable_regs: &HashSet<ArchitecturalRegister>,
        forbidden: &HashSet<u8>,
        labels: &mut LabelAllocator,
        op: DprocOp,
        rd: u8,
        rn: u8,
        rm: u8,
        rs: u8,
        shift: ShiftKind,
    ) -> Option<String> {
        if let Some(rendered) = self.rewrite_dproc_logical_s_rsr_via_exact_carry_barrel(
            scratchable_regs,
            forbidden,
            labels,
            op,
            rd,
            rn,
            rm,
            rs,
            shift,
        ) {
            return Some(rendered);
        }

        self.rewrite_dproc_logical_s_rsr_via_exact_carry_loop(
            scratchable_regs,
            forbidden,
            labels,
            op,
            rd,
            rn,
            rm,
            rs,
            shift,
        )
    }

    fn rewrite_dproc_logical_s_rsr_via_exact_carry_barrel(
        &self,
        scratchable_regs: &HashSet<ArchitecturalRegister>,
        forbidden: &HashSet<u8>,
        labels: &mut LabelAllocator,
        op: DprocOp,
        rd: u8,
        rn: u8,
        rm: u8,
        rs: u8,
        shift: ShiftKind,
    ) -> Option<String> {
        if sorted_scratch_gprs(scratchable_regs, forbidden).len() < 3 {
            return None;
        }

        let mut program = ScratchProgram::new();
        let operand2 = program.new_temp();
        let amount = program.new_temp();
        let carry = program.new_temp();
        let done_label = labels.fresh("scratch_done_shift");

        let mut step_lines = Vec::new();
        for step_amount in [1, 2, 4, 8, 16] {
            let mut bindings = Bindings::new();
            bindings.insert("shift", shift.mnemonic());
            bindings.insert("step_amount", step_amount.to_string());
            bindings.insert_temp("t0", operand2);
            bindings.insert_temp("t1", amount);
            step_lines.push(self.catalog.render(
                "dproc_rsr/variable_shift_barrel_step_exact_carry_s.s.tmpl",
                &bindings,
            )?);
        }

        let mut bindings = Bindings::new();
        bindings.insert("rm", reg_name(rm));
        bindings.insert("rs", reg_name(rs));
        bindings.insert("rn", reg_name(rn));
        bindings.insert("rd", reg_name(rd));
        bindings.insert("barrel_shift_steps", step_lines.join("\n"));
        bindings.insert(
            "barrel_shift_edge_fixup",
            self.barrel_exact_carry_edge_fixup(shift, rm, operand2, amount, carry, &done_label)?,
        );
        bindings.insert(
            "logical_s_line",
            op.result_line(rd, rn, operand2.marker(), true)?,
        );
        bindings.insert("Ldone_shift", done_label);
        bindings.insert_temp("t0", operand2);
        bindings.insert_temp("t1", amount);
        bindings.insert_temp("t2", carry);
        program.append_rendered(self.catalog.render(
            "dproc_rsr/variable_shift_barrel_exact_carry_s.s.tmpl",
            &bindings,
        )?)?;
        program.finish_with_stack_spills(scratchable_regs, forbidden)
    }

    fn barrel_exact_carry_edge_fixup(
        &self,
        shift: ShiftKind,
        rm: u8,
        operand2: LogicalTemp,
        amount: LogicalTemp,
        carry: LogicalTemp,
        done_label: &str,
    ) -> Option<String> {
        let mut bindings = Bindings::new();
        bindings.insert("rm", reg_name(rm));
        bindings.insert("Ldone_shift", done_label);
        bindings.insert_temp("t0", operand2);
        bindings.insert_temp("t1", amount);
        bindings.insert_temp("t2", carry);

        let template = match shift {
            ShiftKind::Lsl | ShiftKind::Lsr => {
                bindings.insert(
                    "amount32_carry_shift",
                    if shift == ShiftKind::Lsl {
                        "lsr #1"
                    } else {
                        "lsl #1"
                    },
                );
                "dproc_rsr/variable_shift_barrel_lsl_lsr_ge32_fixup_exact_carry_s.s.tmpl"
            }
            ShiftKind::Asr => "dproc_rsr/variable_shift_barrel_asr_ge32_fixup_exact_carry_s.s.tmpl",
            ShiftKind::Ror => {
                "dproc_rsr/variable_shift_barrel_ror_low5_zero_fixup_exact_carry_s.s.tmpl"
            }
        };

        self.catalog.render(template, &bindings)
    }

    fn rewrite_dproc_logical_s_rsr_via_exact_carry_loop(
        &self,
        scratchable_regs: &HashSet<ArchitecturalRegister>,
        forbidden: &HashSet<u8>,
        labels: &mut LabelAllocator,
        op: DprocOp,
        rd: u8,
        rn: u8,
        rm: u8,
        rs: u8,
        shift: ShiftKind,
    ) -> Option<String> {
        let mut program = ScratchProgram::new();
        let operand2 = program.new_temp();
        let amount = program.new_temp();
        let mut bindings = Bindings::new();
        bindings.insert("rm", reg_name(rm));
        bindings.insert("rs", reg_name(rs));
        bindings.insert("rn", reg_name(rn));
        bindings.insert("rd", reg_name(rd));
        bindings.insert("shift", shift.mnemonic());
        bindings.insert(
            "logical_s_line",
            op.result_line(rd, rn, operand2.marker(), true)?,
        );
        bindings.insert("Lshift_loop", labels.fresh("scratch_shift_loop"));
        bindings.insert("Lcheck_shift", labels.fresh("scratch_check_shift"));
        bindings.insert("Ldone_shift", labels.fresh("scratch_done_shift"));
        bindings.insert_temp("t0", operand2);
        bindings.insert_temp("t1", amount);
        program.append_rendered(self.catalog.render(
            "dproc_rsr/variable_shift_loop_exact_carry_s.s.tmpl",
            &bindings,
        )?)?;
        program.finish_with_stack_spills(scratchable_regs, forbidden)
    }

    fn rewrite_block_transfer(
        &self,
        instruction: &DecodedInstruction,
        scratchable_regs: &HashSet<ArchitecturalRegister>,
        is_load: bool,
    ) -> Option<String> {
        let base = field_u8(instruction, "rn_addr")?;
        let pre_index = field_bool(instruction, "is_pre_idx_block")?;
        let up = field_bool(instruction, "is_up_offset_block")?;
        let writeback = field_bool(instruction, "do_writeback_block")?;
        let reglist = field_u16(instruction, "block_reglist")?;
        let registers = reglist_registers(reglist);

        if base == 15
            || registers.is_empty()
            || registers.contains(&base)
            || registers.contains(&15)
        {
            return None;
        }

        if is_load
            && registers
                .iter()
                .all(|reg| scratchable_gpr(scratchable_regs, *reg))
            && (!writeback || scratchable_gpr(scratchable_regs, base))
        {
            return Some(String::new());
        }

        let start_offset = block_start_offset(registers.len(), pre_index, up);
        let mut transfer_steps = Vec::new();
        for (idx, reg) in registers.iter().enumerate() {
            let mut bindings = Bindings::new();
            bindings.insert("xfer_op", if is_load { "ldr" } else { "str" });
            bindings.insert("reg", reg_name(*reg));
            bindings.insert("base", reg_name(base));
            bindings.insert("offset", (start_offset + (idx as i32 * 4)).to_string());
            transfer_steps.push(self.catalog.render(
                "block_transfer/transfer_reg_step_preserve_nzcv.s.tmpl",
                &bindings,
            )?);
        }

        let block_writeback = if writeback {
            let mut bindings = Bindings::new();
            bindings.insert("wb_op", if up { "add" } else { "sub" });
            bindings.insert("base", reg_name(base));
            bindings.insert("byte_count", (registers.len() * 4).to_string());
            self.catalog
                .render("block_transfer/writeback_preserve_nzcv.s.tmpl", &bindings)?
        } else {
            String::new()
        };

        let mut bindings = Bindings::new();
        bindings.insert("block_transfer_steps", transfer_steps.join("\n"));
        bindings.insert("block_writeback", block_writeback);

        let template = if is_load {
            "block_transfer/ldm_scalar_preserve_nzcv.s.tmpl"
        } else {
            "block_transfer/stm_scalar_preserve_nzcv.s.tmpl"
        };

        let mut program = ScratchProgram::new();
        program.append_rendered(self.catalog.render(template, &bindings)?)?;
        program.finish(scratchable_regs, &HashSet::new())
    }

    fn append_mul_loop(
        &self,
        program: &mut ScratchProgram,
        rd: u8,
        rm: u8,
        rs: u8,
        loop_label: String,
    ) -> Option<()> {
        let t0 = program.new_temp();
        let t1 = program.new_temp();
        let mut bindings = Bindings::new();
        bindings.insert("rd", reg_name(rd));
        bindings.insert("rm", reg_name(rm));
        bindings.insert("rs", reg_name(rs));
        bindings.insert("Lloop", loop_label);
        bindings.insert_temp("t0", t0);
        bindings.insert_temp("t1", t1);
        program.append_rendered(
            self.catalog
                .render("mul/mul_loop_clobber_nzcv.s.tmpl", &bindings)?,
        )
    }

    fn append_mul_unrolled32(
        &self,
        program: &mut ScratchProgram,
        rd: u8,
        rm: u8,
        rs: u8,
    ) -> Option<()> {
        let t0 = program.new_temp();
        let t1 = program.new_temp();
        let t2 = program.new_temp();
        let mut step_bindings = Bindings::new();
        step_bindings.insert_temp("t0", t0);
        step_bindings.insert_temp("t1", t1);
        step_bindings.insert_temp("t2", t2);
        step_bindings.insert("rd", reg_name(rd));
        let step = self.catalog.render(
            "mul/mul_unrolled32_step_preserve_nzcv.s.tmpl",
            &step_bindings,
        )?;
        let steps = std::iter::repeat(step)
            .take(32)
            .collect::<Vec<_>>()
            .join("\n");

        let mut bindings = Bindings::new();
        bindings.insert("rd", reg_name(rd));
        bindings.insert("rm", reg_name(rm));
        bindings.insert("rs", reg_name(rs));
        bindings.insert("mul_unrolled32_steps", steps);
        bindings.insert_temp("t0", t0);
        bindings.insert_temp("t1", t1);
        bindings.insert_temp("t2", t2);
        program.append_rendered(
            self.catalog
                .render("mul/mul_unrolled32_preserve_nzcv.s.tmpl", &bindings)?,
        )
    }

    fn append_mul32_flag_suffix(&self, program: &mut ScratchProgram, rd: u8) -> Option<()> {
        let mut bindings = Bindings::new();
        bindings.insert("rd", reg_name(rd));
        program.append_rendered(
            self.catalog
                .render("flags/mul32_nz_preserve_cv.s.tmpl", &bindings)?,
        )
    }

    fn append_mull64_flag_suffix(
        &self,
        program: &mut ScratchProgram,
        rdlo: u8,
        rdhi: u8,
    ) -> Option<()> {
        let t0 = program.new_temp();
        let t1 = program.new_temp();
        let mut bindings = Bindings::new();
        bindings.insert("rdlo", reg_name(rdlo));
        bindings.insert("rdhi", reg_name(rdhi));
        bindings.insert_temp("t0", t0);
        bindings.insert_temp("t1", t1);
        program.append_rendered(
            self.catalog
                .render("flags/mull64_nz_preserve_cv.s.tmpl", &bindings)?,
        )
    }

    fn append_variable_shift(
        &self,
        program: &mut ScratchProgram,
        candidate: &ISACandidate,
        shift: ShiftKind,
        rm: u8,
        rs: u8,
        result_line_template: &str,
        preserve_flags: bool,
    ) -> Option<()> {
        let t0 = program.new_temp();
        let t1 = program.new_temp();
        let t2 = preserve_flags.then(|| program.new_temp());
        let t3 = preserve_flags.then(|| program.new_temp());

        let register_and_available = candidate.active_forms.is_empty()
            || candidate
                .active_forms
                .get("logical_s0_reg_op2")
                .is_some_and(|forms| forms.contains("and_register_immediate_shift"));
        let use_mul_mask = preserve_flags
            && !register_and_available
            && candidate
                .active_forms
                .get("multiply_ops_mul")
                .is_some_and(|forms| forms.contains("base"));

        let mut result_line = result_line_template.to_string();
        result_line = result_line.replace(&temp_marker_placeholder(0), &t0.marker());

        let mut step_lines = Vec::new();
        for (log2, amount) in [(0, 1), (1, 2), (2, 4), (3, 8), (4, 16)] {
            let mut bindings = Bindings::new();
            bindings.insert("shift", shift.mnemonic());
            bindings.insert("step_amount", amount.to_string());
            bindings.insert(
                "step_extract",
                if log2 == 0 {
                    t1.marker()
                } else {
                    format!("{}, lsr #{}", t1.marker(), log2)
                },
            );
            bindings.insert_temp("t0", t0);
            bindings.insert_temp("t1", t1);
            if let Some(t2) = t2 {
                bindings.insert_temp("t2", t2);
            }
            if let Some(t3) = t3 {
                bindings.insert_temp("t3", t3);
            }
            let template = if use_mul_mask {
                "dproc_rsr/variable_shift_step_preserve_nzcv_mul.s.tmpl"
            } else if preserve_flags {
                "dproc_rsr/variable_shift_step_preserve_nzcv.s.tmpl"
            } else {
                "dproc_rsr/variable_shift_step_clobber_nzcv.s.tmpl"
            };
            step_lines.push(self.catalog.render(template, &bindings)?);
        }

        let overflow_fixup = if use_mul_mask {
            self.multiply_shift_overflow_fixup(shift, rm, t0, t1, t2?, t3?)
        } else if preserve_flags {
            self.preserve_shift_overflow_fixup(shift, rm, t0, t1, t2?, t3?)
        } else {
            self.clobber_shift_overflow_fixup(shift, rm, t0, t1)
        };

        let mut bindings = Bindings::new();
        bindings.insert("rm", reg_name(rm));
        bindings.insert("rs", reg_name(rs));
        bindings.insert("shift", shift.mnemonic());
        bindings.insert("variable_shift_steps", step_lines.join("\n"));
        bindings.insert("shift_overflow_fixup", overflow_fixup);
        bindings.insert("dproc_result_line", result_line);
        bindings.insert_temp("t0", t0);
        bindings.insert_temp("t1", t1);
        if let Some(t2) = t2 {
            bindings.insert_temp("t2", t2);
        }
        if let Some(t3) = t3 {
            bindings.insert_temp("t3", t3);
        }
        let template = if preserve_flags {
            "dproc_rsr/variable_shift_unrolled_preserve_nzcv.s.tmpl"
        } else {
            "dproc_rsr/variable_shift_unrolled_clobber_nzcv.s.tmpl"
        };
        program.append_rendered(self.catalog.render(template, &bindings)?)
    }

    fn clobber_shift_overflow_fixup(
        &self,
        shift: ShiftKind,
        rm: u8,
        t0: LogicalTemp,
        t1: LogicalTemp,
    ) -> String {
        match shift {
            ShiftKind::Lsl | ShiftKind::Lsr => {
                format!("cmp {}, #32\nmovhs {}, #0", t1.marker(), t0.marker())
            }
            ShiftKind::Asr => format!(
                "cmp {}, #32\nmovhs {}, {}, asr #31",
                t1.marker(),
                t0.marker(),
                reg_name(rm)
            ),
            ShiftKind::Ror => String::new(),
        }
    }

    fn preserve_shift_overflow_fixup(
        &self,
        shift: ShiftKind,
        rm: u8,
        t0: LogicalTemp,
        t1: LogicalTemp,
        t2: LogicalTemp,
        t3: LogicalTemp,
    ) -> String {
        match shift {
            ShiftKind::Lsl | ShiftKind::Lsr => [
                format!("mov {}, {}, lsr #5", t2.marker(), t1.marker()),
                format!("rsb {}, {}, #0", t3.marker(), t2.marker()),
                format!("orr {}, {}, {}", t2.marker(), t2.marker(), t3.marker()),
                format!("mov {}, {}, lsr #31", t2.marker(), t2.marker()),
                format!("rsb {}, {}, #0", t2.marker(), t2.marker()),
                format!("mvn {}, {}", t3.marker(), t2.marker()),
                format!("and {}, {}, {}", t0.marker(), t0.marker(), t3.marker()),
            ]
            .join("\n"),
            ShiftKind::Asr => [
                format!("mov {}, {}, lsr #5", t2.marker(), t1.marker()),
                format!("rsb {}, {}, #0", t3.marker(), t2.marker()),
                format!("orr {}, {}, {}", t2.marker(), t2.marker(), t3.marker()),
                format!("mov {}, {}, lsr #31", t2.marker(), t2.marker()),
                format!("rsb {}, {}, #0", t2.marker(), t2.marker()),
                format!("mov {}, {}, asr #31", t3.marker(), reg_name(rm)),
                format!("and {}, {}, {}", t3.marker(), t3.marker(), t2.marker()),
                format!("mvn {}, {}", t2.marker(), t2.marker()),
                format!("and {}, {}, {}", t0.marker(), t0.marker(), t2.marker()),
                format!("orr {}, {}, {}", t0.marker(), t0.marker(), t3.marker()),
            ]
            .join("\n"),
            ShiftKind::Ror => String::new(),
        }
    }

    /// Select a 0/1 mask with MUL when the candidate has no register AND form.
    /// ARM7TDMI MUL must have a different destination and first source register.
    fn multiply_shift_overflow_fixup(
        &self,
        shift: ShiftKind,
        rm: u8,
        t0: LogicalTemp,
        t1: LogicalTemp,
        t2: LogicalTemp,
        t3: LogicalTemp,
    ) -> String {
        match shift {
            ShiftKind::Lsl | ShiftKind::Lsr => [
                format!("mov {}, {}, lsr #5", t2.marker(), t1.marker()),
                format!("rsb {}, {}, #0", t3.marker(), t2.marker()),
                format!("orr {}, {}, {}", t2.marker(), t2.marker(), t3.marker()),
                format!("mov {}, {}, lsr #31", t2.marker(), t2.marker()),
                format!("rsb {}, {}, #1", t2.marker(), t2.marker()),
                format!("mul {}, {}, {}", t0.marker(), t2.marker(), t0.marker()),
            ]
            .join("\n"),
            ShiftKind::Asr => [
                format!("mov {}, {}, lsr #5", t2.marker(), t1.marker()),
                format!("rsb {}, {}, #0", t3.marker(), t2.marker()),
                format!("orr {}, {}, {}", t2.marker(), t2.marker(), t3.marker()),
                format!("mov {}, {}, lsr #31", t2.marker(), t2.marker()),
                format!("mov {}, {}, asr #31", t3.marker(), reg_name(rm)),
                format!("mul {}, {}, {}", t3.marker(), t2.marker(), t3.marker()),
                format!("rsb {}, {}, #1", t2.marker(), t2.marker()),
                format!("mul {}, {}, {}", t0.marker(), t2.marker(), t0.marker()),
                format!("orr {}, {}, {}", t0.marker(), t0.marker(), t3.marker()),
            ]
            .join("\n"),
            ShiftKind::Ror => String::new(),
        }
    }

    fn wrap_predicated(
        &self,
        cond: Cond,
        body: &str,
        labels: &mut LabelAllocator,
    ) -> Option<String> {
        if cond == Cond::Al {
            return Some(body.to_string());
        }

        let done = labels.fresh("scratch_done");
        let mut bindings = Bindings::new();
        bindings.insert(
            "skip_if_not_cond",
            format!("b{}", cond.inverse().branch_suffix()),
        );
        bindings.insert("Ldone", done);
        bindings.insert("body", body.to_string());
        self.catalog
            .render("guards/predicated_branch_guard.s.tmpl", &bindings)
    }
}

#[derive(Debug, Clone)]
pub struct TemplateCatalog {
    root: PathBuf,
    templates: HashMap<String, ScratchTemplate>,
}

impl TemplateCatalog {
    pub fn load(root: PathBuf) -> io::Result<Self> {
        let mut templates = HashMap::new();
        load_templates_recursive(&root, &root, &mut templates)?;
        Ok(Self { root, templates })
    }

    fn render(&self, relative_path: &str, bindings: &Bindings) -> Option<String> {
        let key = normalize_template_key(relative_path);
        let template = self.templates.get(&key)?;
        substitute_placeholders(&template.body, bindings)
    }

    fn template_temp_names(&self, relative_path: &str) -> Option<Vec<String>> {
        let key = normalize_template_key(relative_path);
        let template = self.templates.get(&key)?;
        let temps = template.metadata.get("temps").map_or("", String::as_str);
        Some(
            temps
                .split(',')
                .map(str::trim)
                .filter(|temp| !temp.is_empty())
                .map(str::to_string)
                .collect(),
        )
    }

    #[allow(dead_code)]
    pub fn root(&self) -> &Path {
        &self.root
    }
}

#[derive(Debug, Clone)]
struct ScratchTemplate {
    metadata: BTreeMap<String, String>,
    body: String,
}

#[derive(Debug, Default, Clone)]
struct Bindings {
    values: HashMap<String, String>,
}

impl Bindings {
    fn new() -> Self {
        Self::default()
    }

    fn insert(&mut self, name: impl Into<String>, value: impl Into<String>) {
        self.values.insert(name.into(), value.into());
    }

    fn insert_temp(&mut self, name: impl Into<String>, temp: LogicalTemp) {
        self.insert(name, temp.marker());
    }

    fn get(&self, name: &str) -> Option<&str> {
        self.values.get(name).map(String::as_str)
    }
}

#[derive(Debug, Clone)]
struct ScratchProgram {
    lines: Vec<String>,
    next_temp: usize,
}

impl ScratchProgram {
    fn new() -> Self {
        Self {
            lines: Vec::new(),
            next_temp: 0,
        }
    }

    fn new_temp(&mut self) -> LogicalTemp {
        let temp = LogicalTemp(self.next_temp);
        self.next_temp += 1;
        temp
    }

    fn append_rendered(&mut self, rendered: String) -> Option<()> {
        if rendered.contains('%') {
            return None;
        }

        self.lines.extend(
            rendered
                .lines()
                .map(str::trim)
                .filter(|line| !line.is_empty())
                .map(str::to_string),
        );
        Some(())
    }

    /// Scratch expansions need several simultaneous temporaries. If liveness leaves too few
    /// registers free, borrow other GPRs and preserve their values on the ARM stack.
    /// The caller excludes every original operand, including sp if the instruction uses it.
    fn finish_with_stack_spills(
        self,
        scratchable_regs: &HashSet<ArchitecturalRegister>,
        forbidden_regs: &HashSet<u8>,
    ) -> Option<String> {
        Self::finish_alternatives_with_stack_spills(&[self], scratchable_regs, forbidden_regs)
    }

    fn finish_alternatives_with_stack_spills(
        alternatives: &[Self],
        scratchable_regs: &HashSet<ArchitecturalRegister>,
        forbidden_regs: &HashSet<u8>,
    ) -> Option<String> {
        let finish = |regs: &HashSet<ArchitecturalRegister>| {
            alternatives
                .iter()
                .find_map(|program| program.finish(regs, forbidden_regs))
        };
        if let Some(rendered) = finish(scratchable_regs) {
            return Some(rendered);
        }
        if alternatives.is_empty() || forbidden_regs.contains(&13) {
            return None;
        }

        let mut augmented_regs = scratchable_regs.clone();
        let mut spilled = Vec::new();
        // TODO: Use a target cost model to compare replacement latency/instruction count
        // against spill/reload memory accesses across templates and spill budgets. A slower
        // low-register expansion may beat a faster expansion that spills more, or vice versa.
        // For now, try every alternative at each budget and choose the fewest spilled registers;
        // retain template order to break ties.
        for identifier in (0..=14).rev() {
            if identifier == 13
                || forbidden_regs.contains(&identifier)
                || scratchable_gpr(scratchable_regs, identifier)
            {
                continue;
            }
            augmented_regs.insert(ArchitecturalRegister {
                identifier,
                identifier_width: 4,
                width: 32,
            });
            spilled.push(identifier);
            if let Some(rendered) = finish(&augmented_regs) {
                // The first successful budget is minimal, so all borrowed registers are needed.
                spilled.sort_unstable();
                let register_list = spilled
                    .into_iter()
                    .map(reg_name)
                    .collect::<Vec<_>>()
                    .join(", ");
                return Some(format!(
                    "stmdb sp!, {{{register_list}}}\n{rendered}\nldmia sp!, {{{register_list}}}"
                ));
            }
        }
        None
    }

    fn finish(
        &self,
        scratchable_regs: &HashSet<ArchitecturalRegister>,
        forbidden_regs: &HashSet<u8>,
    ) -> Option<String> {
        let allocation = allocate_temps(
            &self.lines,
            self.next_temp,
            scratchable_regs,
            forbidden_regs,
        )?;
        let mut rendered = self.lines.join("\n");
        for temp_id in 0..self.next_temp {
            let marker = LogicalTemp(temp_id).marker();
            let reg = allocation.get(&temp_id)?;
            rendered = rendered.replace(&marker, &reg_name(*reg));
        }
        if rendered.contains(TEMP_MARKER_PREFIX) {
            return None;
        }
        Some(rendered)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
struct LogicalTemp(usize);

impl LogicalTemp {
    fn marker(self) -> String {
        format!("{TEMP_MARKER_PREFIX}{}{TEMP_MARKER_SUFFIX}", self.0)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Cond {
    Eq,
    Ne,
    Cs,
    Cc,
    Mi,
    Pl,
    Vs,
    Vc,
    Hi,
    Ls,
    Ge,
    Lt,
    Gt,
    Le,
    Al,
}

impl Cond {
    fn from_bits(value: u8) -> Option<Self> {
        Some(match value {
            0 => Self::Eq,
            1 => Self::Ne,
            2 => Self::Cs,
            3 => Self::Cc,
            4 => Self::Mi,
            5 => Self::Pl,
            6 => Self::Vs,
            7 => Self::Vc,
            8 => Self::Hi,
            9 => Self::Ls,
            10 => Self::Ge,
            11 => Self::Lt,
            12 => Self::Gt,
            13 => Self::Le,
            14 => Self::Al,
            _ => return None,
        })
    }

    fn inverse(self) -> Self {
        match self {
            Self::Eq => Self::Ne,
            Self::Ne => Self::Eq,
            Self::Cs => Self::Cc,
            Self::Cc => Self::Cs,
            Self::Mi => Self::Pl,
            Self::Pl => Self::Mi,
            Self::Vs => Self::Vc,
            Self::Vc => Self::Vs,
            Self::Hi => Self::Ls,
            Self::Ls => Self::Hi,
            Self::Ge => Self::Lt,
            Self::Lt => Self::Ge,
            Self::Gt => Self::Le,
            Self::Le => Self::Gt,
            Self::Al => Self::Al,
        }
    }

    fn branch_suffix(self) -> &'static str {
        match self {
            Self::Eq => "eq",
            Self::Ne => "ne",
            Self::Cs => "cs",
            Self::Cc => "cc",
            Self::Mi => "mi",
            Self::Pl => "pl",
            Self::Vs => "vs",
            Self::Vc => "vc",
            Self::Hi => "hi",
            Self::Ls => "ls",
            Self::Ge => "ge",
            Self::Lt => "lt",
            Self::Gt => "gt",
            Self::Le => "le",
            Self::Al => "",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ShiftKind {
    Lsl,
    Lsr,
    Asr,
    Ror,
}

impl ShiftKind {
    fn from_bits(value: u8) -> Option<Self> {
        Some(match value {
            0 => Self::Lsl,
            1 => Self::Lsr,
            2 => Self::Asr,
            3 => Self::Ror,
            _ => return None,
        })
    }

    fn mnemonic(self) -> &'static str {
        match self {
            Self::Lsl => "lsl",
            Self::Lsr => "lsr",
            Self::Asr => "asr",
            Self::Ror => "ror",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DprocOp {
    And,
    Eor,
    Sub,
    Rsb,
    Add,
    Adc,
    Sbc,
    Rsc,
    Tst,
    Teq,
    Cmp,
    Cmn,
    Orr,
    Mov,
    Bic,
    Mvn,
}

impl DprocOp {
    fn from_form_name(form_name: &str) -> Option<Self> {
        let op = form_name.strip_suffix("_register_shifted_register")?;
        let op = match op {
            "ands" => "and",
            "eors" => "eor",
            "subs" => "sub",
            "rsbs" => "rsb",
            "adds" => "add",
            "adcs" => "adc",
            "sbcs" => "sbc",
            "rscs" => "rsc",
            "orrs" => "orr",
            "movs" => "mov",
            "bics" => "bic",
            "mvns" => "mvn",
            other => other,
        };
        Some(match op {
            "and" => Self::And,
            "eor" => Self::Eor,
            "sub" => Self::Sub,
            "rsb" => Self::Rsb,
            "add" => Self::Add,
            "adc" => Self::Adc,
            "sbc" => Self::Sbc,
            "rsc" => Self::Rsc,
            "tst" => Self::Tst,
            "teq" => Self::Teq,
            "cmp" => Self::Cmp,
            "cmn" => Self::Cmn,
            "orr" => Self::Orr,
            "mov" => Self::Mov,
            "bic" => Self::Bic,
            "mvn" => Self::Mvn,
            _ => return None,
        })
    }

    fn mnemonic(self) -> &'static str {
        match self {
            Self::And => "and",
            Self::Eor => "eor",
            Self::Sub => "sub",
            Self::Rsb => "rsb",
            Self::Add => "add",
            Self::Adc => "adc",
            Self::Sbc => "sbc",
            Self::Rsc => "rsc",
            Self::Tst => "tst",
            Self::Teq => "teq",
            Self::Cmp => "cmp",
            Self::Cmn => "cmn",
            Self::Orr => "orr",
            Self::Mov => "mov",
            Self::Bic => "bic",
            Self::Mvn => "mvn",
        }
    }

    fn is_move(self) -> bool {
        matches!(self, Self::Mov | Self::Mvn)
    }

    fn is_test(self) -> bool {
        matches!(self, Self::Tst | Self::Teq | Self::Cmp | Self::Cmn)
    }

    fn uses_rn(self) -> bool {
        !matches!(self, Self::Mov | Self::Mvn)
    }

    fn reads_carry(self) -> bool {
        matches!(self, Self::Adc | Self::Sbc | Self::Rsc)
    }

    fn has_exact_arithmetic_flags(self) -> bool {
        matches!(
            self,
            Self::Sub
                | Self::Rsb
                | Self::Add
                | Self::Adc
                | Self::Sbc
                | Self::Rsc
                | Self::Cmp
                | Self::Cmn
        )
    }

    fn result_line(self, rd: u8, rn: u8, operand2: String, set_flags: bool) -> Option<String> {
        let mnemonic = if set_flags && !self.is_test() {
            format!("{}s", self.mnemonic())
        } else {
            self.mnemonic().to_string()
        };

        Some(match self {
            Self::Mov | Self::Mvn => format!("{mnemonic} {}, {operand2}", reg_name(rd)),
            Self::Tst | Self::Teq | Self::Cmp | Self::Cmn => {
                format!("{mnemonic} {}, {operand2}", reg_name(rn))
            }
            _ => format!("{mnemonic} {}, {}, {operand2}", reg_name(rd), reg_name(rn)),
        })
    }
}

fn default_template_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(SCRATCH_ROOT)
}

fn load_templates_recursive(
    root: &Path,
    current: &Path,
    templates: &mut HashMap<String, ScratchTemplate>,
) -> io::Result<()> {
    for entry in fs::read_dir(current)? {
        let entry = entry?;
        let path = entry.path();
        if path.is_dir() {
            load_templates_recursive(root, &path, templates)?;
            continue;
        }

        if !path.to_string_lossy().ends_with(".s.tmpl") {
            continue;
        }

        let relative = path
            .strip_prefix(root)
            .expect("template path should be under template root");
        let key = normalize_template_key(&relative.to_string_lossy());
        let source = fs::read_to_string(&path)?;
        let template = parse_template(&source);
        if template
            .metadata
            .get("scratch-template")
            .is_none_or(|version| version != "v1")
        {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!(
                    "template {} is missing @ scratch-template: v1",
                    path.display()
                ),
            ));
        }
        templates.insert(key, template);
    }
    Ok(())
}

fn parse_template(source: &str) -> ScratchTemplate {
    let mut metadata = BTreeMap::new();
    let mut body = Vec::new();

    for line in source.lines() {
        let trimmed = line.trim();
        if let Some(metadata_line) = trimmed.strip_prefix("@ ") {
            if let Some((key, value)) = metadata_line.split_once(':') {
                metadata.insert(key.trim().to_string(), value.trim().to_string());
            }
            continue;
        }
        body.push(line.to_string());
    }

    ScratchTemplate {
        metadata,
        body: body.join("\n"),
    }
}

fn substitute_placeholders(template: &str, bindings: &Bindings) -> Option<String> {
    let re = Regex::new(r"%[A-Za-z_][A-Za-z0-9_]*").expect("placeholder regex is valid");
    let mut output = String::with_capacity(template.len());
    let mut last = 0;

    for found in re.find_iter(template) {
        output.push_str(&template[last..found.start()]);
        let name = &found.as_str()[1..];
        output.push_str(bindings.get(name)?);
        last = found.end();
    }

    output.push_str(&template[last..]);
    Some(output)
}

fn allocate_temps(
    lines: &[String],
    temp_count: usize,
    scratchable_regs: &HashSet<ArchitecturalRegister>,
    forbidden_regs: &HashSet<u8>,
) -> Option<HashMap<usize, u8>> {
    let mut intervals = Vec::new();
    for temp_id in 0..temp_count {
        let marker = LogicalTemp(temp_id).marker();
        let first = lines.iter().position(|line| line.contains(&marker));
        let last = lines.iter().rposition(|line| line.contains(&marker));
        if let (Some(first), Some(last)) = (first, last) {
            intervals.push((temp_id, first, last));
        }
    }

    intervals.sort_by_key(|(_, first, last)| (*first, *last));

    let available_regs = sorted_scratch_gprs(scratchable_regs, forbidden_regs);
    let mut active: Vec<(usize, usize, u8)> = Vec::new();
    let mut allocation = HashMap::new();

    for (temp_id, first, last) in intervals {
        active.retain(|(_, active_last, _)| *active_last >= first);
        let active_regs = active
            .iter()
            .map(|(_, _, reg)| *reg)
            .collect::<HashSet<_>>();
        let reg = available_regs
            .iter()
            .copied()
            .find(|reg| !active_regs.contains(reg))?;
        allocation.insert(temp_id, reg);
        active.push((temp_id, last, reg));
    }

    Some(allocation)
}

fn sorted_scratch_gprs(
    scratchable_regs: &HashSet<ArchitecturalRegister>,
    forbidden_regs: &HashSet<u8>,
) -> Vec<u8> {
    let mut regs = scratchable_regs
        .iter()
        .filter_map(|register| {
            (register.identifier_width == 4
                && register.width == 32
                && register.identifier < 15
                && register.identifier != 13
                && !forbidden_regs.contains(&register.identifier))
            .then_some(register.identifier)
        })
        .collect::<Vec<_>>();
    regs.sort_unstable();
    regs.dedup();
    regs
}

fn instruction_sets_flags(instruction: &DecodedInstruction, op: &DprocOp) -> bool {
    if op.is_test() {
        return true;
    }

    field_bool(instruction, "set_flags").unwrap_or_else(|| {
        instruction
            .form
            .name
            .strip_suffix("_register_shifted_register")
            .is_some_and(|prefix| prefix.ends_with('s'))
    })
}

fn flags_live(scratchable_regs: &HashSet<ArchitecturalRegister>) -> bool {
    (16..=19).any(|identifier| !scratchable_register(scratchable_regs, identifier, 5, 1))
}

fn flags_dead(scratchable_regs: &HashSet<ArchitecturalRegister>) -> bool {
    !flags_live(scratchable_regs)
}

fn nz_dead(scratchable_regs: &HashSet<ArchitecturalRegister>) -> bool {
    scratchable_register(scratchable_regs, 16, 5, 1)
        && scratchable_register(scratchable_regs, 17, 5, 1)
}

fn scratchable_gpr(scratchable_regs: &HashSet<ArchitecturalRegister>, identifier: u8) -> bool {
    scratchable_register(scratchable_regs, identifier, 4, 32)
}

fn scratchable_register(
    scratchable_regs: &HashSet<ArchitecturalRegister>,
    identifier: u8,
    identifier_width: u8,
    width: u8,
) -> bool {
    scratchable_regs.contains(&ArchitecturalRegister {
        identifier,
        identifier_width,
        width,
    })
}

fn reglist_registers(reglist: u16) -> Vec<u8> {
    (0..16)
        .filter(|reg| (reglist & (1 << reg)) != 0)
        .map(|reg| reg as u8)
        .collect()
}

fn block_start_offset(count: usize, pre_index: bool, up: bool) -> i32 {
    let byte_count = count as i32 * 4;
    match (up, pre_index) {
        (true, true) => 4,
        (true, false) => 0,
        (false, true) => -byte_count,
        (false, false) => -byte_count + 4,
    }
}

fn field_u8(instruction: &DecodedInstruction, name: &str) -> Option<u8> {
    Some(instruction.field_value(name)?.to_int() as u8)
}

fn field_u16(instruction: &DecodedInstruction, name: &str) -> Option<u16> {
    Some(instruction.field_value(name)?.to_int() as u16)
}

fn field_bool(instruction: &DecodedInstruction, name: &str) -> Option<bool> {
    Some(field_u8(instruction, name)? != 0)
}

fn reg_name(register: u8) -> String {
    format!("r{register}")
}

fn temp_marker_placeholder(temp_index: usize) -> String {
    format!("{TEMP_MARKER_PREFIX}{temp_index}{TEMP_MARKER_SUFFIX}")
}

fn normalize_template_key(path: &str) -> String {
    path.replace('\\', "/")
}

#[cfg(test)]
mod tests {
    use super::*;
    use isa_minimization::isa_specification::{DecodedField, InstructionForm};

    #[test]
    fn allocator_reuses_registers_for_non_overlapping_template_scopes() {
        let mut program = ScratchProgram::new();
        let a0 = program.new_temp();
        let a1 = program.new_temp();
        let a2 = program.new_temp();
        program
            .append_rendered(format!(
                "mov {}, r0\nadd {}, {}, r1\norr {}, {}, r2",
                a0.marker(),
                a1.marker(),
                a0.marker(),
                a2.marker(),
                a1.marker()
            ))
            .expect("render first scope");
        let b0 = program.new_temp();
        let b1 = program.new_temp();
        program
            .append_rendered(format!(
                "mov {}, r3\nadd {}, {}, r4",
                b0.marker(),
                b1.marker(),
                b0.marker()
            ))
            .expect("render second scope");

        let rendered = program
            .finish(&scratch_regs(0..=2), &HashSet::new())
            .expect("three physical regs should be enough");

        assert!(rendered.contains("r0"));
        assert!(!rendered.contains(TEMP_MARKER_PREFIX));
    }

    #[test]
    fn allocator_keeps_cross_fragment_temp_live() {
        let mut program = ScratchProgram::new();
        let shared = program.new_temp();
        let a1 = program.new_temp();
        let a2 = program.new_temp();
        program
            .append_rendered(format!(
                "mov {}, r0\nadd {}, {}, r1\norr {}, {}, r2",
                shared.marker(),
                a1.marker(),
                shared.marker(),
                a2.marker(),
                a1.marker()
            ))
            .expect("render first scope");
        let b0 = program.new_temp();
        let b1 = program.new_temp();
        program
            .append_rendered(format!(
                "add {}, {}, {}\nadd {}, {}, {}\norr {}, {}, {}",
                b0.marker(),
                shared.marker(),
                a1.marker(),
                b1.marker(),
                b0.marker(),
                a2.marker(),
                b1.marker(),
                b1.marker(),
                a1.marker()
            ))
            .expect("render second scope");

        assert!(
            program
                .clone()
                .finish(&scratch_regs(0..=2), &HashSet::new())
                .is_none(),
            "shared temp overlaps both scopes, so three regs are insufficient"
        );
        assert!(
            program
                .finish(&scratch_regs(0..=3), &HashSet::new())
                .is_some(),
            "four regs cover the real max live pressure"
        );
    }

    #[test]
    fn spill_selection_prefers_fewer_saves_across_alternatives() {
        let program = |temps: usize, destination: u8| {
            let mut program = ScratchProgram::new();
            let temps = (0..temps).map(|_| program.new_temp()).collect::<Vec<_>>();
            for temp in &temps {
                program
                    .append_rendered(format!("mov {}, #1", temp.marker()))
                    .unwrap();
            }
            for temp in temps {
                program
                    .append_rendered(format!(
                        "add r{destination}, r{destination}, {}",
                        temp.marker()
                    ))
                    .unwrap();
            }
            program
        };
        // Put the higher-pressure expansion first: template order must not win over spill count.
        let alternatives = [program(3, 0), program(2, 1)];
        for (free, expected_save) in [
            (vec![4, 5], None),
            (vec![4], Some("r14")),
            (vec![], Some("r12, r14")),
        ] {
            let rendered = ScratchProgram::finish_alternatives_with_stack_spills(
                &alternatives,
                &scratch_regs(free),
                &HashSet::from([0, 1]),
            )
            .unwrap();
            assert!(rendered.contains("add r1, r1,"));
            assert!(!rendered.contains("add r0, r0,"));
            if let Some(registers) = expected_save {
                assert!(rendered.starts_with(&format!("stmdb sp!, {{{registers}}}\n")));
                assert!(rendered.ends_with(&format!("\nldmia sp!, {{{registers}}}")));
            } else {
                assert!(!rendered.contains("sp!"));
            }
        }
    }

    #[test]
    fn default_catalog_loads_templates_with_v1_metadata() {
        let processor = ScratchReplacementProcessor::load_default().expect("load templates");

        assert!(processor.template_count() >= 30);
        assert_eq!(
            processor
                .template_metadata("mul/mul_loop_clobber_nzcv.s.tmpl")
                .and_then(|metadata| metadata.get("scratch-template"))
                .map(String::as_str),
            Some("v1")
        );
    }

    #[test]
    fn mull_selection_exposes_clobber_then_preserve_alternatives_when_flags_are_dead() {
        let processor = ScratchReplacementProcessor::load_default().expect("load templates");
        let candidates = processor.mull_template_candidates(true, false, false);

        assert_eq!(
            candidates
                .iter()
                .map(|candidate| candidate.path)
                .collect::<Vec<_>>(),
            vec![
                "mull/umull_via_mul16_clobber_nzcv.s.tmpl",
                "mull/umull_via_mul16_preserve_nzcv.s.tmpl"
            ]
        );
    }

    fn scratch_regs(range: impl IntoIterator<Item = u8>) -> HashSet<ArchitecturalRegister> {
        range
            .into_iter()
            .map(|identifier| ArchitecturalRegister {
                identifier,
                identifier_width: 4,
                width: 32,
            })
            .chain((16..=19).map(|identifier| ArchitecturalRegister {
                identifier,
                identifier_width: 5,
                width: 1,
            }))
            .collect()
    }

    #[allow(dead_code)]
    fn decoded(name: &str, form_name: &str, fields: &[(&str, u128, usize)]) -> DecodedInstruction {
        DecodedInstruction {
            name: name.to_string(),
            form: InstructionForm::new(form_name),
            bits: Vec::new(),
            fields: fields
                .iter()
                .map(|(name, value, width)| DecodedField {
                    name: Some((*name).to_string()),
                    value: bit_pattern(*value, *width),
                    merge_mode: isa_minimization::isa_specification::MergeMode::Uses,
                    is_immediate: false,
                    is_register_read: false,
                    is_register_write: false,
                })
                .collect(),
            branch_instruction: None,
            mem_addr: 0,
            static_instruction: false,
            scratch_rewriteable: false,
            assembly_line: 0,
        }
    }

    fn bit_pattern(value: u128, width: usize) -> isa_minimization::bit::BitPattern {
        let bits = (0..width)
            .rev()
            .map(|idx| {
                if ((value >> idx) & 1) == 0 {
                    isa_minimization::bit::Bit::Low
                } else {
                    isa_minimization::bit::Bit::High
                }
            })
            .collect();
        isa_minimization::bit::BitPattern::new(bits)
    }
}
