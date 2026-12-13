fn main() -> anyhow::Result<()> {
    tailor_core::target::dispatch(
        std::env::args_os(),
        &[&tailor_arm7tdmi::Factory, &tailor_riscv::Factory],
        "arm7tdmi-arm",
    )
}
