pub use tailor_core::pipeline::*;
pub mod board;
mod jobs;

const FILLER: u32 = 0xe1a0_0000;
const LAUNCH: u32 = 0xea00_3ffe;
/// Words the board fetches whatever the program: the reset branch and the
/// speculative filler. Every pipeline policy must keep them legal.
pub const FETCH: [u32; 2] = [LAUNCH, FILLER];

pub fn check_fetch(bdd: &crate::bdd::Bdd, legal: crate::bdd::Id) -> anyhow::Result<()> {
    anyhow::ensure!(
        bdd.test(legal, FILLER) && bdd.test(legal, LAUNCH),
        "pipeline board requires the legal reset branch and speculative filler"
    );
    Ok(())
}
