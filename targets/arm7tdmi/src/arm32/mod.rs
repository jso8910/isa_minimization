//! Shared ARM-state port for the linked image and source-assembly frontends.
pub mod arm;
pub mod core_profile;
pub mod flow;
pub mod lower;
pub mod program;
pub mod stoke_arm;

pub mod definitions;

#[cfg(test)]
mod derived_effects_tests;
#[cfg(test)]
mod spec_tests;

/// Sign-extend the ARM branch's 24-bit word displacement and use the
/// architectural PC value, which is eight bytes past the instruction.
fn branch_target(pc: u32, word: u32) -> u32 {
    pc.wrapping_add(8)
        .wrapping_add(((word << 8) as i32 >> 6) as u32)
}
