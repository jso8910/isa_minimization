# Working on TAILOR

- Comment code clearly and concisely. Explain non-obvious logic, invariants, and correctness assumptions where the reader needs them. Keep comments synchronized with the implementation.
- Communicate clearly and concisely. Lead with results, evidence, and any limitations. Ask only for decisions that materially affect the outcome.
- Keep documentation in docs/ clear, concise, and current. Explain each important algorithm, its assumptions, and how to test it. Update the relevant document in the same change as the behavior.
- Prioritize the quality of the generated CPU and program. Spend more optimizer runtime when it improves the result, within any explicit user-specified budget.
- Write the tool in Rust. Use Embench for application tests. Keep the supplied manual, Verilog and Liberty file unchanged.
- Never report estimates as measurements. Verify instruction legality, software behavior and hardware equivalence separately. Keep failed proofs and unsupported cases visible.
- Run cargo fmt --check and cargo test before handing off. Report which Embench programs and hardware checks actually ran.
- Keep docs/attribution.md current in the same change as any new source, idea, dependency, data set or borrowed code. Distinguish direct use from background references. Record author, source, version or revision, relevant files, license or notice, and modifications. Never invent missing credits.
- Keep docs/porting.md current when changing the ISA, toolchain, runtime, core bindings or port assumptions.
