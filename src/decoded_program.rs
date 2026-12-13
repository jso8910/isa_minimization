//! Decoded instruction sequence shared by the rewrite verifier and test executor.

use crate::isa_specification::DecodedInstruction;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Program(Vec<DecodedInstruction>);

impl Program {
    pub fn from_instructions(instructions: Vec<DecodedInstruction>) -> Self {
        Self(instructions)
    }

    pub fn iter_instructions(&self) -> impl Iterator<Item = &DecodedInstruction> {
        self.0.iter()
    }
}
