//! A decoded instruction sequence consumed by the concrete executor and
//! equivalence checker. Optional slots let the experimental search keep
//! stable mutation indices.

use crate::isa_specification::DecodedInstruction;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProgramInstr {
    UNUSED,
    Instruction(DecodedInstruction),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Program {
    pub instructions: Vec<ProgramInstr>,
}

impl Program {
    pub fn from_instructions(instructions: Vec<DecodedInstruction>, length: usize) -> Self {
        assert!(instructions.len() <= length);
        let mut program_seq = vec![ProgramInstr::UNUSED; length];

        for (i, instr) in instructions.into_iter().enumerate() {
            program_seq[i] = ProgramInstr::Instruction(instr);
        }

        Program {
            instructions: program_seq,
        }
    }

    pub fn iter_enumerate_instructions(
        &self,
    ) -> impl Iterator<Item = (usize, &DecodedInstruction)> {
        self.instructions
            .iter()
            .enumerate()
            .filter_map(|(idx, instr)| match instr {
                ProgramInstr::UNUSED => None,
                ProgramInstr::Instruction(i) => Some((idx, i)),
            })
    }

    pub fn iter_instructions(&self) -> impl Iterator<Item = &DecodedInstruction> {
        self.iter_enumerate_instructions()
            .map(|(_, instruction)| instruction)
    }
}
