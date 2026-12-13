//! Compile TAILOR forms as a disjunction of conjunctions. Do not take the
//! Cartesian product of all field choices as fields_to_encodings does.
use crate::{
    bdd::{Bdd, Id},
    bit::{Bit, BitPattern},
    isa_optimization::ISACandidate,
    isa_specification::{FieldUses, ISA},
};
use anyhow::{Result, bail, ensure};

pub type Cube = (u32, u32);
pub type Form = Vec<Vec<Cube>>;

fn cube(pattern: &BitPattern, offset: usize) -> Result<Cube> {
    let (mut mask, mut value) = (0, 0);
    for (i, bit) in pattern.bits.iter().enumerate() {
        let flag = 1 << (31 - offset - i);
        match bit {
            Bit::Var => continue,
            Bit::High => value |= flag,
            Bit::Low => (),
            Bit::Test => bail!("test bit in an ISA candidate"),
        }
        mask |= flag;
    }
    Ok((mask, value))
}

pub fn fields(isa: &ISA, candidate: &ISACandidate) -> Result<Vec<Form>> {
    let mut forms = Vec::new();
    for inst in &isa.instructions {
        for form in &inst.forms {
            if !candidate
                .active_forms
                .get(&inst.name)
                .is_some_and(|f| f.contains(&form.name))
            {
                continue;
            }
            ensure!(
                form.width() == 32,
                "expected 32-bit words for {}",
                form.name
            );
            let mut pos = 0;
            let mut conditions = Vec::new();
            for f in &form.fields {
                let name = f.name.as_deref().unwrap_or("__const__");
                let patterns: Vec<_> = match f.name.as_ref() {
                    None => vec![&f.pattern],
                    Some(n) => match candidate.valid_field_uses.get(n) {
                        Some(FieldUses::Uses { patterns, .. }) => patterns.iter().collect(),
                        Some(FieldUses::VariableBits { pattern, .. }) => pattern.iter().collect(),
                        None => vec![],
                    },
                };
                let mut options = vec![];
                for pattern in patterns {
                    ensure!(
                        pattern.len() == f.pattern.len(),
                        "invalid field width for {name}"
                    );
                    for p in form.constrain_variable_bits(pattern, pos, name) {
                        options.push(cube(&p, pos)?);
                    }
                }
                options.sort_unstable();
                options.dedup();
                conditions.push(options);
                pos += f.pattern.len();
            }
            forms.push(conditions);
        }
    }
    Ok(forms)
}

pub fn compile(b: &mut Bdd, forms: &[Form]) -> Id {
    let mut set = 0;
    for form in forms {
        let mut accepted = 1;
        for choices in form {
            let mut field = 0;
            for &(mask, value) in choices {
                let term = b.cube(mask, value);
                field = b.or(field, term);
            }
            accepted = b.and(accepted, field);
        }
        set = b.or(set, accepted);
    }
    set
}

/// Independent expansion for regression checks on small, frozen policies.
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn arraysum_matches_expanded_candidate() -> Result<()> {
        let isa = crate::arm32::definitions::isa();
        let cand = crate::candidate_io::read_candidate(
            std::path::Path::new("tests/fixtures/arraysum.json"),
            &isa,
        )
        .map_err(anyhow::Error::msg)?;
        let mut b = Bdd::new();
        let direct = compile(&mut b, &fields(&isa, &cand)?);
        let mut reference = 0;
        for inst in &isa.instructions {
            for form in &inst.forms {
                if !cand.active_forms[&inst.name].contains(&form.name) {
                    continue;
                }
                for p in form.fields_to_encodings(&cand.valid_field_uses) {
                    let (m, v) = cube(&p, 0)?;
                    let c = b.cube(m, v);
                    reference = b.or(reference, c);
                }
            }
        }
        assert_ne!(reference, 0);
        assert_eq!(b.xor(reference, direct), 0);
        Ok(())
    }
}
