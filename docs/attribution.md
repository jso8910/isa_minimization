# Sources and attribution

## Code and data used directly

- Jason Rosenzweig, [TAILOR](https://github.com/jso8910/isa_minimization), local branch `prototype/rewrite-integration` at `c20425a5fa94536d9e762ad15731ce02f46ab860`, including the changes saved in local snapshot `218760d548b2255ee9e14cb131d0d008031039fe` on 12 December 2026. The production workflow uses the Rust ARM ISA, effects, Z3 checker, candidate interchange, Pest Verilog parser and liberty-db reader from TAILOR. Source spans and binary truth tables adapt the readers for symbolic pruning and SAT miter construction. The earlier source-assembly path and its scratch templates are in `a685009`. No root license was found. Preserve upstream notices.
- Jason proposed application-specific genetic search, arbitrary field restrictions, symbolic gate removal, profiling, program rewriting with a programmable subset, and scheduling searches from similar past cases. He selected ARM, Rust, Embench, newlib and STOKE.
- OpenAI Codex, local isaopt workspace, 12 December 2026. Direct ports include `src/bdd.rs`, ARM lowering, interpreter, liveness, ELF handling, `isa/`, runtime startup, board, linker script, rules, predicate, GA, estimator, netlist and verification code in `src/bin/tailor/`. Here they share the TAILOR solver, consume both policy formats, support cache feedback, gate simulation and capped selection. The frozen arraysum fixture was produced by TAILOR's ARM optimizer from `examples/arraysum.bin` and previously saved as `scripts/comparison/arraysum-worktree.json` in isaopt. The SHA restriction reproduces isaopt's bit-6 experiment. No separate license was supplied.
- Codex wrote the new Rust walk, ARM binding, field compiler, persistent database, adapters, tests, scripts and documentation for this branch. No GreenThumb or STOKE implementation code or learned replacements were imported.
- Advanced RISC Machines Ltd, [ARM7TDMI Data Sheet, ARM DDI 0029E](../../ARM7TDMI-Manual-1995.pdf), August 1995, copyright 1995 ARM. Chapters 3–4 inform the ARM programmer's model, encodings, operands, shifts, flags, branches and memory behavior in `isa/arm.json` and the ARM Rust modules. The supplied copy carries the publisher's notice. Sections 3.9.1 (exception entry), 4.5.4–4.5.5 (S-form writes to R15, PC+12 with register shifts), 4.7.1/4.8.1 (multiply restrictions), 4.9.4, 4.11.6 (base in the register list) and 10.7 (load write-back order) are the reference for `arm32/core_profile.rs`, `arm32/spec_tests.rs` and the related fixes in `arm.rs` and `definitions.rs`; the supervisor profile's restriction to four modes is a local choice.
- The designer supplied [arm32_core_syn.v](../examples/arm32_core_syn.v). The branch includes the designer’s corrected 32-bit-address netlist verbatim. It was generated on 12 December 2026 at 17:49:30 CST with Cadence Genus 18.14-s037_1. SHA-256 `5a7815b9af312c25b8ba104cd6d9756b544667c89273b23102b78efa50a95943`. The earlier netlist is available in `2900de3`. See [results](results.md) for the test of the designer’s NZCV fix. Ownership and redistribution terms are unspecified here.
- Nangate Inc., [Nangate Open Cell Library, typical corner](../examples/NangateOpenCellLibrary_typical.lib), revision 1.0, 10 February 2011, copyright 2004–2011. The gate model and area estimates use the file's Boolean functions and cell areas. ABC uses the same library. Its header refers to a separate license agreement.

- Jason Rosenzweig, [arm32_single_cycle cf97b016](https://github.com/jso8910/arm32_single_cycle/tree/cf97b016cbd29c2e504b18aca382324c587b2378). Its README credits [TaylorEssien/forecast](https://github.com/TaylorEssien/forecast) for module interfaces. No root RTL license found. `runtime/cycle_tb.v` adapts TAILOR's cycle harness to the linked memory map and UART, checks globals/heap and uses the original register file. `runtime/model.sh` adjusts address width in the build directory and generates cell models from Liberty.
- The archived assembly path at `a685009` used [Cygwin/newlib c2ccfae9](https://github.com/cygwin/cygwin/tree/c2ccfae99752ce1f52806efd1b06bbb2cc60b849) with the designer's local `libgloss/arm/crt0.S` edit for NO_MODE_STACK_INIT. The archived patch captures that change. See COPYING.NEWLIB and COPYING.LIBGLOSS. The precise build provenance of the copied assembly cache is unknown. The current GCC path links the installed newlib.

- `crates/tailor-core/src/effect_analysis.rs` follows the method of `src/program_analysis.rs` in Jason Rosenzweig's TAILOR: collapse the decoded effects, skip false guards, and treat only constant-true guards as kills. The code is new. It reports unresolved registers as unknown instead of omitting them, and adds possible writes and memory accesses. The decode index in `isa_specification.rs` is original code written by Claude for this branch.
- `spec_forms` in `crates/tailor-core/src/isa.rs`, which generates policy forms from an `ISA` specification, and the RISC-V vocabulary in `targets/riscv/src/isa.rs` are original code written by Claude. The encodings they reproduce are those of the earlier hand-written RISC-V forms table, which is kept as a test oracle.

## Pipeline support

- Jason Rosenzweig and OpenAI Codex, local `arm32_single_cycle` core at
  `3ca38de`, based on the original ARM implementation credited above.
  `isa/arm-pipeline.json` binds this core. No RTL from the pipeline repository
  is copied into TAILOR. `runtime/pipeline_tb.v` adapts the existing TAILOR
  memory board to the scalar data port and loads the ELF's instruction map
  separately.
- Codex wrote the taint propagation, protected partitioning, and policy
  certificate integration for this branch. Pipeline field analysis reuses
  TAILOR's existing instruction BDD and derives consumer-pin proposals
  from the elaborated decode functions. Yosys and Berkeley ABC are used
  as external tools, with the notices listed below. ABC's PDR engine certifies
  the absence of a reachable observable difference. The branch uses its
  engine directly through a generated AIGER model.
- Claude Code wrote proof reuse for policy subsets, the certificate registry,
  and the fitted area credit in
  `crates/tailor-core/src/pipeline/certificate.rs`. The credit uses ordinary
  least squares. It uses TAILOR's existing BDD and proof engines. No external
  code was imported and no dependency was added.
- Codex implemented post-decode trace proposals in
  `src/bin/tailor/pipeline/trace.rs`. It reuses TAILOR's BDD to generate legal
  input streams and uses Verilator, credited below, to sample the elaborated
  graph. Its directed late-selector RTL regression is original. Sampling
  provides hypotheses for the PDR proof. A multi-output PDR screen looks for
  counterexamples to sampled constants. Codex wrote the generated harnesses
  for the screen and the exact two-copy miter in `src/bin/tailor/pipeline/miter.rs`.
  Both use the same external Yosys/ABC tools. No simulator, solver, or miter
  implementation code was imported.
- Codex implemented arithmetic precision proposals in
  `src/bin/tailor/pipeline/netlist.rs` and carry-aware taint propagation in
  `pipeline/taint.rs`. They use the low-bit dependency of modular
  arithmetic and Yosys's word-cell connections. No arithmetic or formal
  checker implementation was imported. The optional standard mapping mode
  invokes the default Yosys `abc` script using the tools and Liberty file
  credited below.
- Aaron R. Bradley, [SAT-Based Model Checking without Unrolling](https://theory.stanford.edu/~arbrad/papers/IC3.pdf),
  VMCAI 2011, pp. 70–87, DOI
  [10.1007/978-3-642-18275-4_7](https://doi.org/10.1007/978-3-642-18275-4_7).
  Background for unbounded SAT reachability. TAILOR invokes ABC's engine.
- Mohit Tiwari, Hassan M. G. Wassel, Bita Mazloom, Shashidhar Mysore,
  Frederic T. Chong, and Timothy Sherwood,
  [Complete Information Flow Tracking from the Gates Up](https://people.cs.uchicago.edu/~ftchong/papers/ASPLOS-09-glift.pdf),
  ASPLOS 2009, pp. 109–120, © ACM. Background precedent for propagating
  hardware dependency tags. No implementation was imported. TAILOR works
  on word-level RTL cells and certifies edits under an instruction policy.

## STOKE and local changes

- Eric Schkufza, Rahul Sharma and Alex Aiken, [Stochastic Superoptimization](https://theory.stanford.edu/~aiken/publications/papers/asplos13.pdf), ASPLOS 2013, © ACM. Sections 3.2 and 4.1–4.6 inform `src/stoke.rs` and `src/arm32/stoke_arm.rs`. These use the four proposal types, symmetric Metropolis–Hastings, two phases, live bit error, wrong-register credit, symbolic validation and counterexamples. Local adaptations include two slots, a policy-filtered finite ARM vocabulary, disjoint mutation buckets, 12 initial tests, fixed inverse temperature 0.5, fetched instruction cost, a 250 ms proof limit and fail-closed timeouts. `stoke::search_with` also draws on the paper's optimization phase, which starts from known-correct code. The vocabulary extension, cost bound, restart policy and per-proof limit are local additions. `crates/tailor-core/src/stoke_isa.rs`, written by Claude Code in December 2026, applies the same paper (§4.3 test cases, Eq. 15 wrong-register credit, §4.5 validation with counterexamples) to a pool derived from TAILOR's ISA forms, strict evaluator, effect analysis and Z3 check. No STOKE code was used. Its per-field value domains, word cache and register-0 filter are local design choices.
- `src/bin/tailor/database.rs` uses a local legal-word signature, nearest attempts, a prior, exploration, and measured gain per search time. Background precedents follow. No Bayesian model, collaborative filtering library, oriented distance or alternative synthesis score is used.

| Authors and source | Background | Notice |
|---|---|---|
| Sorav Bansal and Alex Aiken, [Automatic Generation of Peephole Superoptimizers](https://theory.stanford.edu/~aiken/publications/papers/asplos06.pdf), ASPLOS 2006, §3.2 | Indexing candidate equivalences by execution fingerprints | © 2006 ACM |
| Stefano Cereda, Gianluca Palermo, Paolo Cremonesi and Stefano Doni, [A Collaborative Filtering Approach for the Automatic Tuning of Compiler Optimisations](https://arxiv.org/abs/2005.04092v2), LCTES 2020, [DOI](https://doi.org/10.1145/3372799.3394361) | Comparing responses to shared optimizations, Eq. 5 | © 2020 owner/authors, ACM publication rights |
| Jasper Snoek, Hugo Larochelle and Ryan P. Adams, [Practical Bayesian Optimization of Machine Learning Algorithms](https://proceedings.neurips.cc/paper_files/paper/2012/file/05311655a15b75fab86956663e1819cd-Paper.pdf), NIPS 2012, §3.2 | Precedent for ranking by expected improvement per second | No reuse license verified |

- Haoran “Allen” Jin and Jirong Yang (equal contributors), Barry Lyu, Ruijie “Jerry” Gao and Nathan Bleier, University of Michigan. [æSIP: µArch-aware ASIP-ISA Co-Design via Program Synthesis, Equality Saturation, and External Don’t Cares](https://jerrygao.me/assets/papers/aesip.pdf), ISCA 2026, pp. 1512–1528, [DOI 10.1109/ISCA66397.2026.00112](https://doi.org/10.1109/ISCA66397.2026.00112). © 2026 IEEE. Designer-supplied link, reviewed 12 December 2026. PDF SHA-256 `46940806e0f18b5879b657f053ec535e0c36cab83ec4136682d126c4425e002c`. No artifact, implementation, figures or rewrite library were imported or executed. The runtime cap in `main.rs` is a local adaptation of latency-constrained selection. No global ILP or equality saturation is used.

## Technical references

These are credits for the methods and standards used. Some were located retrospectively to document the underlying ideas. They do not imply the authors supplied project code or endorsed these implementation choices.

[Logic optimization](logic-optimization.md) places the citations next to the relevant methods. Papers cited as precedents are reference material only. Their publication notices apply, and no paper code or figures were copied. Yosys and ABC are used directly as external programs under the notices below.

| Method used here | Reference |
|---|---|
| Reduced ordered decision diagrams, unique tables, Boolean apply and the memoized intersection test in `bdd.rs` | R. E. Bryant, [Graph-Based Algorithms for Boolean Function Manipulation](https://doi.org/10.1109/TC.1986.1676819), 1986 |
| Symbolic simulation with conservative sets of values in `hardware.rs` | R. E. Bryant and C.-J. H. Seger, [Digital Circuit Verification using Partially-Ordered State Models](https://www.cs.cmu.edu/~bryant/pubdir/ismvl94.pdf), 1994 |
| External input restrictions as synthesis don’t-cares | Hamid Savoj and Robert K. Brayton, [The Use of Observability and External Don't Cares for the Simplification of Multi-Level Networks](https://doi.org/10.1145/123186.123280), DAC 1990, pp. 297–301. TAILOR applies this idea to legal instruction words in `hardware.rs`. |
| Boolean difference used in the pin-sensitivity test in `hardware.rs` | Sheldon B. Akers Jr., [On a Theory of Boolean Functions](https://doi.org/10.1137/0107041), SIAM, 1959, pp. 487–498, © SIAM. |
| Ordered propagation of observability and compatible changes | R. K. Brayton, [Compatible Observability Don’t Cares Revisited](https://www.cecs.uci.edu/~papers/compendium94-03/papers/2001/iccad01/pdffiles/10a_3.pdf), 2001, including discussion of Savoj's earlier work |
| Historical precedent for paired signal values in `hardware.rs` | J. Paul Roth, [Diagnosis of Automata Failures: A Calculus and a Method](https://doi.org/10.1147/rd.104.0278), IBM Journal of Research and Development, 1966, pp. 278–291. TAILOR uses its own instruction-indexed BDD proof. |
| SAT comparison of combinational logic between state boundaries in `proof.rs` | E. I. Goldberg, M. R. Prasad and R. K. Brayton, [Using SAT for Combinational Equivalence Checking](https://doi.org/10.1109/DATE.2001.915010), 2001 |
| Circuit information-flow tracking as a precedent for may-differ tags in `pipeline/taint.rs` | Mohit Tiwari, Hassan M. G. Wassel, Bita Mazloom, Shashidhar Mysore, Frederic T. Chong and Timothy Sherwood, [Complete Information Flow Tracking from the Gates Up](https://doi.org/10.1145/1508284.1508258), ASPLOS 2009, pp. 109–120, © ACM. The word-level propagation and resource abstraction are TAILOR code. |
| Inductive sequential safety checking in `pipeline/taint.rs` | Aaron R. Bradley, [SAT-Based Model Checking without Unrolling](https://doi.org/10.1007/978-3-642-18275-4_7), VMCAI 2011, pp. 70–87, and Niklas Eén, Alan Mishchenko and Robert K. Brayton, [Efficient Implementation of Property Directed Reachability](https://people.eecs.berkeley.edu/~alanmi/publications/2011/fmcad11_pdr.pdf), FMCAD 2011, pp. 125–134. TAILOR invokes ABC’s PDR engine. |
| Sequential reduction before PDR in `pipeline.rs` (`prove_sequential`) | Background: C. A. J. van Eijk, Sequential equivalence checking based on structural similarities, IEEE Transactions on Computer-Aided Design 19(7), 2000 (signal correspondence), and C. E. Leiserson and J. B. Saxe, Retiming synchronous circuitry, Algorithmica 6, 1991 (retiming). TAILOR invokes ABC’s `scorr`, `dc2` and `dretime -f` commands; no code was copied. |
| Synthesis and mapping in `proof.rs` and `pipeline.rs` | Clifford Wolf and Johann Glaser, [Yosys – A Free Verilog Synthesis Suite](https://research.jku.at/de/publications/yosys-a-free-verilog-synthesis-suite/), Austrochip 2013, and Robert K. Brayton and Alan Mishchenko, [ABC: An Academic Industrial-Strength Verification Tool](https://doi.org/10.1007/978-3-642-14295-6_5), CAV 2010, pp. 24–40. Tool versions and licenses are under External tools. |
| Pareto ranking, crowding and elitist selection in `search.rs` (preset `run` and open-ended `explore`) | K. Deb, A. Pratap, S. Agarwal and T. Meyarivan, [NSGA-II](https://doi.org/10.1109/4235.996017), 2002 |
| Pseudorandom shifts and XORs in the search, `genome.rs` and tests | G. Marsaglia, [Xorshift RNGs](https://www.jstatsoft.org/article/view/v008i14), 2003 |
| Backward dataflow and fixed-point liveness in `crates/tailor-core/src/liveness.rs`, generalized from the ARM analysis in `flow.rs` | G. A. Kildall, [A Unified Approach to Global Program Optimization](https://doi.org/10.1145/512927.512945), 1973 |
| Bounded instruction enumeration and solver-based validation in `superopt.rs`, `rewrite.rs` and `tests/rules.smt2` | H. Massalin, [Superoptimizer](https://doi.org/10.1145/36205.36194), 1987, and R. Joshi, G. Nelson and K. H. Randall, [Denali](https://people.csail.mit.edu/randall/papers/abstracts/denali.html), 2002 |
| Address-preserving redirection to out-of-line code in `rewrite.rs` | Related binary rewriting work by G. J. Duck, X. Gao and A. Roychoudhury, [Binary Rewriting without Control Flow Recovery](https://doi.org/10.1145/3385412.3385972), 2020. This project uses ARM branches and ELF mapping symbols |
| ELF segments, mapping symbols, calling convention and ABI | [System V ELF specification](https://gabi.xinuos.com/), Arm's [AAELF32](https://github.com/ARM-software/abi-aa/blob/main/aaelf32/aaelf32.rst) and [AAPCS32](https://github.com/ARM-software/abi-aa/blob/main/aapcs32/aapcs32.rst). The private spill region is a project-specific board assumption |
| Fixed-width arithmetic, shifts, carry, signed product correction and minimum-cost shift splitting | ARM DDI 0029E §4, standard binary long multiplication, two's-complement identities and dynamic programming. The specific Rust sequences and recurrences, including register-only constant construction and XOR via Boolean identities, were written for this project |

## Embench programs and harness

The tests compile an unmodified local checkout of [Embench-IoT at 09c2ed8c](https://github.com/embench/embench-iot/tree/09c2ed8c3b7008c95d08b038de4a3f6dc103ed70). See its [authors](https://github.com/embench/embench-iot/blob/09c2ed8c3b7008c95d08b038de4a3f6dc103ed70/AUTHORS), [COPYING](https://github.com/embench/embench-iot/blob/09c2ed8c3b7008c95d08b038de4a3f6dc103ed70/COPYING), [support files](https://github.com/embench/embench-iot/tree/09c2ed8c3b7008c95d08b038de4a3f6dc103ed70/support) and [per-benchmark source notices](https://github.com/embench/embench-iot/tree/09c2ed8c3b7008c95d08b038de4a3f6dc103ed70/src). ELFs and disassemblies contain compiled benchmark and library code. The suite's verification functions produced the pass/fail results. The area, timing and instruction measurements in this project were made locally.

The harness uses `main.c`, `beebsc.c` and headers from Embench and its Bristol/Embecosm Embedded Benchmark Suite (BEEBS) predecessor. Credits include Embecosm Ltd, University of Bristol, James Pallister and Jeremy Bennett. The suite README credits D. Patterson, J. Bennett, P. Dabbelt, C. Garlati, G. S. Madhusudan and T. Mudge for its rationale. Most of the following source files carry GPL-3.0-or-later notices. Individual source headers record additional terms and earlier versions.

| Program | Additional credits recorded upstream |
|---|---|
| aha-mont64 | Hacker's Delight, Montgomery multiplication and Knuth's Algorithm M |
| crc32 | Snippets and Gary S. Brown |
| depthconv | TensorFlow Authors, 2024, Apache-2.0. Embench converted the depthwise kernel and test to C |
| edn, matmult-int | Mälardalen WCET collection, Björn Lisper acknowledged in the headers |
| huffbench | Scott Robert Ladd, Coyote Gulch |
| md5sum | [Creationix](https://gist.github.com/creationix/4710780), adapted by Julian Kunkel, MIT |
| nettle-aes, nettle-sha256 | Nettle, Niels Möller, Rafael R. Sevilla (AES), Graham Markall and Embecosm |
| nsichneu, statemate | C-LAB, Paderborn, Sea2CHaRy and STARC-generated benchmarks |
| picojpeg | Rich Geldreich, picojpeg v1.1 |
| qrduino | [tz1/qrduino](https://github.com/tz1/qrduino) |
| sglib-combined | Marian Vittek, SGLIB 1.0.3, with its own notice in `sglib.h` |
| slre | Sergey Lyubka and Cesanta Software Ltd |
| tarfind | Julian Kunkel, MIT |
| ud | SNU-RT and MDH WCET collections, S.-S. Lim, Turbo C Programming for Engineering |
| wikisort | [BonzaiThePenguin/WikiSort](https://github.com/BonzaiThePenguin/WikiSort) |
| xgboost | Zachary Susskind and Konrad Moron |

## Application-specific attribution

Each C build writes `application.map`. The archive member list shows which newlib and GCC runtime object files the linker selected, together with the symbols that caused their inclusion. Consult the section map for discarded code. Both the original and the address-preserving rewritten ELF derive from these inputs. Future application sources and their notices are separate inputs. The benchmark authors for the documented runs are listed above.

## External tools and linked libraries

- The Rust Project's [Rust compiler, standard library](https://github.com/rust-lang/rust) and [Cargo](https://github.com/rust-lang/cargo) 1.95.0 build the tool. Rustfmt checks formatting. See the Rust Project contributors’ [Apache-2.0 and MIT notices](https://github.com/rust-lang/rust/blob/master/COPYRIGHT).
- [GNU GCC](https://gcc.gnu.org/) 16.2.0 and [GNU Binutils](https://www.gnu.org/software/binutils/) 2.47.20260726 compile, assemble, link and disassemble the test programs. Generated ELFs can include GCC's [libgcc runtime](https://gcc.gnu.org/onlinedocs/gccint/Libgcc.html) and [newlib](https://sourceware.org/newlib/) 4.6.0 libc and libm. See the [newlib system-call interface](https://sourceware.org/newlib/libc.html), [component notices](https://sourceware.org/newlib/COPYING.NEWLIB) and [GCC runtime exception](https://gcc.gnu.org/runtime-exception.html). The local C board routines implement the interfaces.
- [Yosys](https://github.com/YosysHQ/yosys) 0.66, revision 86f2ddebc-dirty, Claire Xenia Wolf, YosysHQ and contributors ([ISC notice](https://github.com/YosysHQ/yosys/blob/main/COPYING)), handles Liberty import, Verilog, synthesis and SAT. Scripts use the [Yosys command reference](https://yosyshq.readthedocs.io/projects/yosys/en/latest/) and local help. [Berkeley ABC](https://people.eecs.berkeley.edu/~alanmi/abc/abc.htm) 1.01 performs mapping. See the [Regents of the University of California notice](https://github.com/berkeley-abc/abc/blob/master/copyright.txt). [Z3](https://github.com/Z3Prover/z3) 4.16.0 from Microsoft Research and contributors ([MIT notice](https://github.com/Z3Prover/z3/blob/master/LICENSE.txt)) checks [SMT-LIB bit vectors](https://smt-lib.org/theories-FixedSizeBitVectors.shtml). The same theory defines zero divisors for `UnsignedDivide` and `UnsignedRemainder` in `crates/tailor-core/src/instruction_semantics.rs`.
- [GNU coreutils](https://www.gnu.org/software/coreutils/) supplies `timeout`. The benchmark runner uses [GNU Bash](https://www.gnu.org/software/bash/). Development and validation also used [Git](https://git-scm.com/), [Poppler](https://poppler.freedesktop.org/)'s `pdftotext`, shell utilities, [Python](https://www.python.org/) for editing and aggregating measurements, and the original isaopt measurements. These utilities contribute no source files to the Rust binary.

- [Verilator](https://verilator.org/) 5.054 by Wilson Snyder and contributors (LGPL-3.0 or Artistic-2.0) compiles the gate models. The archived assembly example used [LLVM Clang](https://clang.llvm.org/) 23.1.7 (Apache-2.0 with LLVM exceptions). GNU Make, C++ and the host system libraries build the simulations.

## Rust dependencies

[Cargo.toml](../Cargo.toml) identifies direct dependencies. [Cargo.lock](../Cargo.lock) gives exact versions and checksums, including target-specific packages. The following notices come from the corresponding package manifests. Where no person is named, the repository or package identifies the contributor group. No package was modified.

| Published package | Authors or project | License |
|---|---|---|
| [adler2 2.0.1](https://crates.io/crates/adler2/2.0.1) | Jonas Schievink, oyvindln | 0BSD OR MIT OR Apache-2.0 |
| [ahash 0.8.12](https://crates.io/crates/ahash/0.8.12) | Tom Kaitchuck | MIT OR Apache-2.0 |
| [aho-corasick 1.1.4](https://crates.io/crates/aho-corasick/1.1.4) | Andrew Gallant | Unlicense OR MIT |
| [anstream 1.0.0](https://crates.io/crates/anstream/1.0.0) | rust-cli/anstyle.git contributors | MIT OR Apache-2.0 |
| [anstyle 1.0.14](https://crates.io/crates/anstyle/1.0.14) | rust-cli/anstyle.git contributors | MIT OR Apache-2.0 |
| [anstyle-parse 1.0.0](https://crates.io/crates/anstyle-parse/1.0.0) | rust-cli/anstyle.git contributors | MIT OR Apache-2.0 |
| [anstyle-query 1.1.5](https://crates.io/crates/anstyle-query/1.1.5) | rust-cli/anstyle.git contributors | MIT OR Apache-2.0 |
| [anstyle-wincon 3.0.12](https://crates.io/crates/anstyle-wincon/3.0.12) | rust-cli/anstyle.git contributors | MIT OR Apache-2.0 |
| [anyhow 1.0.104](https://crates.io/crates/anyhow/1.0.104) | David Tolnay | MIT OR Apache-2.0 |
| [autocfg 1.5.1](https://crates.io/crates/autocfg/1.5.1) | Josh Stone | Apache-2.0 OR MIT |
| [biodivine-lib-bdd 0.6.3](https://crates.io/crates/biodivine-lib-bdd/0.6.3) | Samuel Pastva | MIT |
| [bitflags 2.13.0](https://crates.io/crates/bitflags/2.13.0) | The Rust Project Developers | MIT OR Apache-2.0 |
| [block-buffer 0.10.4](https://crates.io/crates/block-buffer/0.10.4) | RustCrypto Developers | MIT OR Apache-2.0 |
| [bumpalo 3.20.3](https://crates.io/crates/bumpalo/3.20.3) | Nick Fitzgerald | MIT OR Apache-2.0 |
| [byteorder 1.5.0](https://crates.io/crates/byteorder/1.5.0) | Andrew Gallant | Unlicense OR MIT |
| [cfg-if 1.0.4](https://crates.io/crates/cfg-if/1.0.4) | Alex Crichton | MIT OR Apache-2.0 |
| [chacha20 0.10.1](https://crates.io/crates/chacha20/0.10.1) | RustCrypto Developers | MIT OR Apache-2.0 |
| [clap 4.6.7](https://crates.io/crates/clap/4.6.7) | clap-rs/clap contributors | MIT OR Apache-2.0 |
| [clap_builder 4.6.7](https://crates.io/crates/clap_builder/4.6.7) | clap-rs/clap contributors | MIT OR Apache-2.0 |
| [clap_derive 4.6.7](https://crates.io/crates/clap_derive/4.6.7) | clap-rs/clap contributors | MIT OR Apache-2.0 |
| [clap_lex 1.1.0](https://crates.io/crates/clap_lex/1.1.0) | clap-rs/clap contributors | MIT OR Apache-2.0 |
| [colorchoice 1.0.5](https://crates.io/crates/colorchoice/1.0.5) | rust-cli/anstyle.git contributors | MIT OR Apache-2.0 |
| [const-random 0.1.18](https://crates.io/crates/const-random/0.1.18) | Tom Kaitchuck | MIT OR Apache-2.0 |
| [const-random-macro 0.1.16](https://crates.io/crates/const-random-macro/0.1.16) | Tom Kaitchuck | MIT OR Apache-2.0 |
| [cpufeatures 0.2.17](https://crates.io/crates/cpufeatures/0.2.17) | RustCrypto Developers | MIT OR Apache-2.0 |
| [cpufeatures 0.3.0](https://crates.io/crates/cpufeatures/0.3.0) | RustCrypto Developers | MIT OR Apache-2.0 |
| [crc32fast 1.5.0](https://crates.io/crates/crc32fast/1.5.0) | Sam Rijs, Alex Crichton | MIT OR Apache-2.0 |
| [crossbeam-deque 0.8.6](https://crates.io/crates/crossbeam-deque/0.8.6) | crossbeam-rs/crossbeam contributors | MIT OR Apache-2.0 |
| [crossbeam-epoch 0.9.18](https://crates.io/crates/crossbeam-epoch/0.9.18) | crossbeam-rs/crossbeam contributors | MIT OR Apache-2.0 |
| [crossbeam-utils 0.8.21](https://crates.io/crates/crossbeam-utils/0.8.21) | crossbeam-rs/crossbeam contributors | MIT OR Apache-2.0 |
| [crunchy 0.2.4](https://crates.io/crates/crunchy/0.2.4) | Eira Fransham | MIT |
| [crypto-common 0.1.7](https://crates.io/crates/crypto-common/0.1.7) | RustCrypto Developers | MIT OR Apache-2.0 |
| [digest 0.10.7](https://crates.io/crates/digest/0.10.7) | RustCrypto Developers | MIT OR Apache-2.0 |
| [duplicate 2.0.1](https://crates.io/crates/duplicate/2.0.1) | Emad Jacob Maroun | MIT OR Apache-2.0 |
| [either 1.16.0](https://crates.io/crates/either/1.16.0) | rayon-rs/either contributors | MIT OR Apache-2.0 |
| [equivalent 1.0.2](https://crates.io/crates/equivalent/1.0.2) | indexmap-rs/equivalent contributors | Apache-2.0 OR MIT |
| [fast-float2 0.2.3](https://crates.io/crates/fast-float2/0.2.3) | Ivan Smirnov, Alex Huszagh | MIT OR Apache-2.0 |
| [flate2 1.1.9](https://crates.io/crates/flate2/1.1.9) | Alex Crichton, Josh Triplett | MIT OR Apache-2.0 |
| [foldhash 0.2.0](https://crates.io/crates/foldhash/0.2.0) | Orson Peters | Zlib |
| [futures-core 0.3.32](https://crates.io/crates/futures-core/0.3.32) | rust-lang/futures-rs contributors | MIT OR Apache-2.0 |
| [futures-task 0.3.32](https://crates.io/crates/futures-task/0.3.32) | rust-lang/futures-rs contributors | MIT OR Apache-2.0 |
| [futures-util 0.3.32](https://crates.io/crates/futures-util/0.3.32) | rust-lang/futures-rs contributors | MIT OR Apache-2.0 |
| [fxhash 0.2.1](https://crates.io/crates/fxhash/0.2.1) | cbreeden | Apache-2.0/MIT |
| [generic-array 0.14.7](https://crates.io/crates/generic-array/0.14.7) | Bartłomiej Kamiński, Aaron Trent | MIT |
| [getrandom 0.2.17](https://crates.io/crates/getrandom/0.2.17) | The Rand Project Developers | MIT OR Apache-2.0 |
| [getrandom 0.3.4](https://crates.io/crates/getrandom/0.3.4) | The Rand Project Developers | MIT OR Apache-2.0 |
| [getrandom 0.4.3](https://crates.io/crates/getrandom/0.4.3) | The Rand Project Developers | MIT OR Apache-2.0 |
| [hashbrown 0.17.1](https://crates.io/crates/hashbrown/0.17.1) | rust-lang/hashbrown contributors | MIT OR Apache-2.0 |
| [heck 0.5.0](https://crates.io/crates/heck/0.5.0) | withoutboats/heck contributors | MIT OR Apache-2.0 |
| [indexmap 2.14.0](https://crates.io/crates/indexmap/2.14.0) | indexmap-rs/indexmap contributors | Apache-2.0 OR MIT |
| [is_terminal_polyfill 1.70.2](https://crates.io/crates/is_terminal_polyfill/1.70.2) | polyfill-rs/is_terminal_polyfill contributors | MIT OR Apache-2.0 |
| [itertools 0.14.0](https://crates.io/crates/itertools/0.14.0) | bluss | MIT OR Apache-2.0 |
| [itoa 1.0.18](https://crates.io/crates/itoa/1.0.18) | David Tolnay | MIT OR Apache-2.0 |
| [js-sys 0.3.99](https://crates.io/crates/js-sys/0.3.99) | The wasm-bindgen Developers | MIT OR Apache-2.0 |
| [lexical-core 1.0.6](https://crates.io/crates/lexical-core/1.0.6) | Alex Huszagh | MIT/Apache-2.0 |
| [lexical-parse-float 1.0.6](https://crates.io/crates/lexical-parse-float/1.0.6) | Alex Huszagh | MIT/Apache-2.0 |
| [lexical-parse-integer 1.0.6](https://crates.io/crates/lexical-parse-integer/1.0.6) | Alex Huszagh | MIT/Apache-2.0 |
| [lexical-util 1.0.7](https://crates.io/crates/lexical-util/1.0.7) | Alex Huszagh | MIT/Apache-2.0 |
| [lexical-write-float 1.0.6](https://crates.io/crates/lexical-write-float/1.0.6) | Alex Huszagh | MIT/Apache-2.0 |
| [lexical-write-integer 1.0.6](https://crates.io/crates/lexical-write-integer/1.0.6) | Alex Huszagh | MIT/Apache-2.0 |
| [libc 0.2.186](https://crates.io/crates/libc/0.2.186) | The Rust Project Developers | MIT OR Apache-2.0 |
| [liberty-db 0.17.5](https://crates.io/crates/liberty-db/0.17.5) | Junzhuo | MIT |
| [liberty-macros 0.17.5](https://crates.io/crates/liberty-macros/0.17.5) | Junzhuo | MIT |
| [log 0.4.32](https://crates.io/crates/log/0.4.32) | The Rust Project Developers | MIT OR Apache-2.0 |
| [memchr 2.8.1](https://crates.io/crates/memchr/2.8.1) | Andrew Gallant, bluss | Unlicense OR MIT |
| [miniz_oxide 0.8.9](https://crates.io/crates/miniz_oxide/0.8.9) | Frommi, oyvindln, Rich Geldreich richgel99@gmail.com | MIT OR Zlib OR Apache-2.0 |
| [mut_set 0.9.0](https://crates.io/crates/mut_set/0.9.0) | Junzhuo | MIT |
| [mut_set_derive 0.9.0](https://crates.io/crates/mut_set_derive/0.9.0) | Junzhuo | MIT |
| [nom 8.0.0](https://crates.io/crates/nom/8.0.0) | contact@geoffroycouprie.com | MIT |
| [num-bigint 0.4.6](https://crates.io/crates/num-bigint/0.4.6) | The Rust Project Developers | MIT OR Apache-2.0 |
| [num-integer 0.1.46](https://crates.io/crates/num-integer/0.1.46) | The Rust Project Developers | MIT OR Apache-2.0 |
| [num-rational 0.4.2](https://crates.io/crates/num-rational/0.4.2) | The Rust Project Developers | MIT OR Apache-2.0 |
| [num-traits 0.2.19](https://crates.io/crates/num-traits/0.2.19) | The Rust Project Developers | MIT OR Apache-2.0 |
| [once_cell 1.21.4](https://crates.io/crates/once_cell/1.21.4) | Aleksey Kladov | MIT OR Apache-2.0 |
| [once_cell_polyfill 1.70.2](https://crates.io/crates/once_cell_polyfill/1.70.2) | polyfill-rs/once_cell_polyfill contributors | MIT OR Apache-2.0 |
| [ordered-float 5.3.0](https://crates.io/crates/ordered-float/5.3.0) | Jonathan Reem, Matt Brubeck | MIT |
| [pest 2.8.6](https://crates.io/crates/pest/2.8.6) | Dragoș Tiselice | MIT OR Apache-2.0 |
| [pest_derive 2.8.6](https://crates.io/crates/pest_derive/2.8.6) | Dragoș Tiselice | MIT OR Apache-2.0 |
| [pest_generator 2.8.6](https://crates.io/crates/pest_generator/2.8.6) | Dragoș Tiselice | MIT OR Apache-2.0 |
| [pest_meta 2.8.6](https://crates.io/crates/pest_meta/2.8.6) | Dragoș Tiselice | MIT OR Apache-2.0 |
| [pin-project-lite 0.2.17](https://crates.io/crates/pin-project-lite/0.2.17) | taiki-e/pin-project-lite contributors | Apache-2.0 OR MIT |
| [pkg-config 0.3.33](https://crates.io/crates/pkg-config/0.3.33) | Alex Crichton | MIT OR Apache-2.0 |
| [portable-atomic 1.13.1](https://crates.io/crates/portable-atomic/1.13.1) | taiki-e/portable-atomic contributors | Apache-2.0 OR MIT |
| [ppv-lite86 0.2.21](https://crates.io/crates/ppv-lite86/0.2.21) | The CryptoCorrosion Contributors | MIT OR Apache-2.0 |
| [proc-macro2 1.0.106](https://crates.io/crates/proc-macro2/1.0.106) | David Tolnay, Alex Crichton | MIT OR Apache-2.0 |
| [proc-macro2-diagnostics 0.10.1](https://crates.io/crates/proc-macro2-diagnostics/0.10.1) | Sergio Benitez | MIT/Apache-2.0 |
| [quote 1.0.45](https://crates.io/crates/quote/1.0.45) | David Tolnay | MIT OR Apache-2.0 |
| [r-efi 5.3.0](https://crates.io/crates/r-efi/5.3.0) | r-efi/r-efi contributors | MIT OR Apache-2.0 OR LGPL-2.1-or-later |
| [r-efi 6.0.0](https://crates.io/crates/r-efi/6.0.0) | r-efi/r-efi contributors | MIT OR Apache-2.0 OR LGPL-2.1-or-later |
| [rand 0.8.6](https://crates.io/crates/rand/0.8.6) | The Rand Project Developers, The Rust Project Developers | MIT OR Apache-2.0 |
| [rand 0.10.2](https://crates.io/crates/rand/0.10.2) | The Rand Project Developers, The Rust Project Developers | MIT OR Apache-2.0 |
| [rand_chacha 0.3.1](https://crates.io/crates/rand_chacha/0.3.1) | The Rand Project Developers, The Rust Project Developers, The CryptoCorrosion Contributors | MIT OR Apache-2.0 |
| [rand_core 0.6.4](https://crates.io/crates/rand_core/0.6.4) | The Rand Project Developers, The Rust Project Developers | MIT OR Apache-2.0 |
| [rand_core 0.10.1](https://crates.io/crates/rand_core/0.10.1) | The Rand Project Developers | MIT OR Apache-2.0 |
| [rayon 1.12.0](https://crates.io/crates/rayon/1.12.0) | rayon-rs/rayon contributors | MIT OR Apache-2.0 |
| [rayon-core 1.13.0](https://crates.io/crates/rayon-core/1.13.0) | rayon-rs/rayon contributors | MIT OR Apache-2.0 |
| [regex 1.12.3](https://crates.io/crates/regex/1.12.3) | The Rust Project Developers, Andrew Gallant | MIT OR Apache-2.0 |
| [regex-automata 0.4.14](https://crates.io/crates/regex-automata/0.4.14) | The Rust Project Developers, Andrew Gallant | MIT OR Apache-2.0 |
| [regex-syntax 0.8.10](https://crates.io/crates/regex-syntax/0.8.10) | The Rust Project Developers, Andrew Gallant | MIT OR Apache-2.0 |
| [rhai 1.25.1](https://crates.io/crates/rhai/1.25.1) | Jonathan Turner, Lukáš Hozda, Stephen Chung, jhwgh1968 | MIT OR Apache-2.0 |
| [rhai_codegen 3.2.0](https://crates.io/crates/rhai_codegen/3.2.0) | jhwgh1968, Stephen Chung | MIT OR Apache-2.0 |
| [rustversion 1.0.22](https://crates.io/crates/rustversion/1.0.22) | David Tolnay | MIT OR Apache-2.0 |
| [serde 1.0.228](https://crates.io/crates/serde/1.0.228) | Erick Tryzelaar, David Tolnay | MIT OR Apache-2.0 |
| [serde_core 1.0.228](https://crates.io/crates/serde_core/1.0.228) | Erick Tryzelaar, David Tolnay | MIT OR Apache-2.0 |
| [serde_derive 1.0.228](https://crates.io/crates/serde_derive/1.0.228) | Erick Tryzelaar, David Tolnay | MIT OR Apache-2.0 |
| [serde_json 1.0.150](https://crates.io/crates/serde_json/1.0.150) | Erick Tryzelaar, David Tolnay | MIT OR Apache-2.0 |
| [sha2 0.10.9](https://crates.io/crates/sha2/0.10.9) | RustCrypto Developers | MIT OR Apache-2.0 |
| [simd-adler32 0.3.9](https://crates.io/crates/simd-adler32/0.3.9) | Marvin Countryman | MIT |
| [slab 0.4.12](https://crates.io/crates/slab/0.4.12) | Carl Lerche | MIT |
| [smallvec 1.15.1](https://crates.io/crates/smallvec/1.15.1) | The Servo Project Developers | MIT OR Apache-2.0 |
| [smartstring 1.0.1](https://crates.io/crates/smartstring/1.0.1) | Bodil Stokke | MPL-2.0+ |
| [static_assertions 1.1.0](https://crates.io/crates/static_assertions/1.1.0) | Nikolai Vazquez | MIT OR Apache-2.0 |
| [strsim 0.11.1](https://crates.io/crates/strsim/0.11.1) | Danny Guo, maxbachmann | MIT |
| [strum 0.27.2](https://crates.io/crates/strum/0.27.2) | Peter Glotfelty | MIT |
| [strum_macros 0.27.2](https://crates.io/crates/strum_macros/0.27.2) | Peter Glotfelty | MIT |
| [syn 2.0.117](https://crates.io/crates/syn/2.0.117) | David Tolnay | MIT OR Apache-2.0 |
| [syn 3.0.10](https://crates.io/crates/syn/3.0.10) | David Tolnay | MIT OR Apache-2.0 |
| [thin-vec 0.2.18](https://crates.io/crates/thin-vec/0.2.18) | Aria Beingessner | MIT OR Apache-2.0 |
| [thiserror 2.0.18](https://crates.io/crates/thiserror/2.0.18) | David Tolnay | MIT OR Apache-2.0 |
| [thiserror-impl 2.0.18](https://crates.io/crates/thiserror-impl/2.0.18) | David Tolnay | MIT OR Apache-2.0 |
| [tiny-keccak 2.0.2](https://crates.io/crates/tiny-keccak/2.0.2) | debris | CC0-1.0 |
| [typenum 1.20.1](https://crates.io/crates/typenum/1.20.1) | paholg/typenum contributors | MIT OR Apache-2.0 |
| [ucd-trie 0.1.7](https://crates.io/crates/ucd-trie/0.1.7) | Andrew Gallant | MIT OR Apache-2.0 |
| [unicode-ident 1.0.24](https://crates.io/crates/unicode-ident/1.0.24) | David Tolnay | (MIT OR Apache-2.0) AND Unicode-3.0 |
| [utf8parse 0.2.2](https://crates.io/crates/utf8parse/0.2.2) | Joe Wilm, Christian Duerr | Apache-2.0 OR MIT |
| [version_check 0.9.5](https://crates.io/crates/version_check/0.9.5) | Sergio Benitez | MIT/Apache-2.0 |
| [wasi 0.11.1+wasi-snapshot-preview1](https://crates.io/crates/wasi/0.11.1+wasi-snapshot-preview1) | The Cranelift Project Developers | Apache-2.0 WITH LLVM-exception OR Apache-2.0 OR MIT |
| [wasip2 1.0.3+wasi-0.2.9](https://crates.io/crates/wasip2/1.0.3+wasi-0.2.9) | bytecodealliance/wasi-rs contributors | Apache-2.0 WITH LLVM-exception OR Apache-2.0 OR MIT |
| [wasm-bindgen 0.2.122](https://crates.io/crates/wasm-bindgen/0.2.122) | The wasm-bindgen Developers | MIT OR Apache-2.0 |
| [wasm-bindgen-macro 0.2.122](https://crates.io/crates/wasm-bindgen-macro/0.2.122) | The wasm-bindgen Developers | MIT OR Apache-2.0 |
| [wasm-bindgen-macro-support 0.2.122](https://crates.io/crates/wasm-bindgen-macro-support/0.2.122) | The wasm-bindgen Developers | MIT OR Apache-2.0 |
| [wasm-bindgen-shared 0.2.122](https://crates.io/crates/wasm-bindgen-shared/0.2.122) | The wasm-bindgen Developers | MIT OR Apache-2.0 |
| [web-time 1.1.0](https://crates.io/crates/web-time/1.1.0) | daxpedda/web-time contributors | MIT OR Apache-2.0 |
| [windows-link 0.2.1](https://crates.io/crates/windows-link/0.2.1) | microsoft/windows-rs contributors | MIT OR Apache-2.0 |
| [windows-sys 0.61.2](https://crates.io/crates/windows-sys/0.61.2) | microsoft/windows-rs contributors | MIT OR Apache-2.0 |
| [wit-bindgen 0.57.1](https://crates.io/crates/wit-bindgen/0.57.1) | Alex Crichton | Apache-2.0 WITH LLVM-exception OR Apache-2.0 OR MIT |
| [z3 0.20.2](https://crates.io/crates/z3/0.20.2) | Graydon Hoare, Bruce Mitchener, Nick Fitzgerald, Mark DenHoed | MIT |
| [z3-sys 0.11.0](https://crates.io/crates/z3-sys/0.11.0) | Graydon Hoare, Bruce Mitchener, Nick Fitzgerald, Mark DenHoed | MIT |
| [zerocopy 0.8.50](https://crates.io/crates/zerocopy/0.8.50) | Joshua Liebow-Feeser, Jack Wrenn | BSD-2-Clause OR Apache-2.0 OR MIT |
| [zerocopy-derive 0.8.50](https://crates.io/crates/zerocopy-derive/0.8.50) | Joshua Liebow-Feeser, Jack Wrenn | BSD-2-Clause OR Apache-2.0 OR MIT |
| [zmij 1.0.21](https://crates.io/crates/zmij/1.0.21) | David Tolnay | MIT |

## Predicated flags regression

Codex reduced the failing `qrduino` trace to a direct-core regression in `tests/conditional_flags.v`. It uses [Icarus Verilog](https://github.com/steveicarus/iverilog) 13.0, revision v13_0-dirty, by Stephen Williams and contributors under GPL-2.0, to run the Genus netlist with Yosys Liberty models. See the test and `scripts/check-flags.sh`.

## RISC-V target and Ibex reproduction

| Source | Use and modifications |
|---|---|
| [RISC-V International, Unprivileged ISA, 2025-05-08](https://docs.riscv.org/reference/isa/v20250508/unpriv/colophon.html), RV32I 2.1 and M 2.0, CC BY 4.0 | Encoding fields, RV32 execution semantics, and the defined M arithmetic edge cases in `targets/riscv/src/{isa,machine,rewrite,stoke_rv}.rs`, the signed division helpers in `crates/tailor-core/src/instruction_semantics.rs`, and the RV32IM effect specification in `targets/riscv/src/definitions.rs`. No spec implementation code is included. |
| RISC-V International, Zicsr 2.0 in the Unprivileged ISA manual above, and the Machine-Level ISA of the Privileged Architecture manual from the same release, CC BY 4.0 | Standard reference for the machine-mode core profile in `targets/riscv/src/{core_profile,definitions,machine}.rs`: CSR instruction semantics, `mstatus` MIE/MPIE stacking, direct-mode `mtvec`, `mepc`, `mcause` codes 2, 3, 5, 7 and 11, `mtval` and MRET. Local choices where the manual leaves freedom: `mtval` is 0 for ECALL and EBREAK, only M-mode exists, and the CSR masks above. The target-neutral `crates/tailor-core/src/core_definition.rs` is project code. No spec text or code is included. |
| [Jin, Yang, Lyu, Gao and Bleier, æSIP, ISCA 2026](https://jerrygao.me/assets/papers/aesip.pdf) and [æSIP artifact 30120e35](https://github.com/CrucibleComputingGroup/aesip/tree/30120e35f965ce328eb84833422a2426eca06ca3), artifact GPL-3.0 | The paper is comparative background. The experiment directly elaborates the external artifact's `PdatScorrWrapper/ScorrPdat/ibex_core_with_rf.sv`. The build-local copy omits two unsupported disabled RF checks and an unused RF output. No artifact RTL or rewrite code is bundled. |
| [lowRISC Ibex 8d171a16](https://github.com/lowRISC/ibex/tree/8d171a16d013fd31f5486b5af0a83c935687d9cc), Apache-2.0 and vendor notices | Verilog design under test. The upstream archive is used directly. `targets/riscv/ibex` supplies the local bus adapter, binding, and board. |
| [newlib, Sourceware and contributors](https://sourceware.org/newlib/), revision [9e09d6ed](https://sourceware.org/git/?p=newlib-cygwin.git;a=commit;h=9e09d6ed83cce4777a5950412647ccc603040409), per-file notices | Linked bare-metal libc built for RV32IM ILP32. No newlib source or binaries were copied into this repository. The RV32 startup, memory map, and syscall shims are local. |
| [Embench-IoT 09c2ed8](https://github.com/embench/embench-iot/tree/09c2ed8c3b7008c95d08b038de4a3f6dc103ed70), per-file notices | External acceptance workloads and supplied benchmark harness. TAILOR compiles the sources unchanged with its own board hooks. |
| [Sail RISC-V 0.13.1](https://github.com/riscv/sail-riscv), BSD-2-Clause | Independent software execution check. The local test changes the simulator memory map to match the linked image. No simulator code is imported. |
| [Yosys-Slang](https://github.com/povik/yosys-slang), MIT | External SystemVerilog frontend for pinned Ibex sources. The resulting word-level JSON uses the existing Yosys and ABC backend. |

The original Rust RISC-V target uses the shared STOKE search already
attributed above. Its in-place vocabulary, ABI spills, shift/add product,
and restoring integer division are local implementations. The legal-bus
constant certificate applies Boolean implication to electrical pin
substitution and uses equal next-state functions for induction. Its
general hardware edit and liveness proofs retain the existing ABC basis.


## Smaller software fallback bases

- Jason requested smaller primitives for both targets and emphasized
  reuse of automated lowering across ISAs.
- Claude E. Shannon, [A Symbolic Analysis of Relay and Switching Circuits](https://doi.org/10.1109/T-AIEE.1938.5057767), 1938, IEEE publication notice.
  Background for Boolean cofactors in `crates/tailor-core/src/lowering.rs`.
  The decision-tree search and truth-table register search are local
  Rust implementations. They use the target semantics credited above.
- The additive helpers use standard words modulo 2³² and two's-complement
  identities. The exact AND/NOT search and the target adapters are local
  code. The existing STOKE path remains available under its prior
  attribution. The measurements in `docs/fallback-basis.md` use the
  previously credited Embench revision and synthesis/simulation tools.
- Jason proposed requiring at least one way to do each kind of operation in
  place of a fixed encoding list. Claude Code wrote the solver in
  `crates/tailor-core/src/capability.rs`. No implementation was imported.
- Henry S. Warren, Jr., *Hacker's Delight*, 2nd ed., Addison-Wesley, 2012,
  section 8-2 (multiply high signed and unsigned from 16-bit halves). Direct
  use of the published algorithm for the RISC-V MULH/MULHSU/MULHU recipe in
  `targets/riscv/src/rewrite.rs` (`partial_products`). The Rust code, the
  MULHSU shift choice and the register plan are local; no code was copied.
- Background only: LLVM's RISC-V constant materialization
  (`llvm/lib/Target/RISCV/MCTargetDesc/RISCVMatInt.cpp`, Apache-2.0 with
  LLVM exceptions) also builds constants from ADDI and SLLI by the trailing
  zero count. `shifted_constant` in `rewrite.rs` is a local implementation
  of the same idea; no LLVM code was copied.
- Donald E. Knuth, [A Generalization of Dijkstra's Algorithm](https://doi.org/10.1016/0020-0190(77)90002-3),
  Information Processing Letters 6(1), 1977, pp. 1–5. Background for choosing
  the cheapest acyclic derivation.

For the longer Ibex evaluation, TAILOR uses the abstraction-refinement
mode of the same ABC 1.01 PDR engine (`pdr -t`, as described in its
local command help). This is an external solver option in
`crates/tailor-core/src/pipeline/taint.rs`. The invariant still certifies
the original sequential witness. See the existing ABC notice above.

The `ai-rewrite` Ibex results use Embench `primecount` from the æSIP
artifact's Embench copy. Its board-support includes were removed and
`CPU_MHZ` was renamed to `GLOBAL_SCALE_FACTOR` locally. The run failed,
and no file from that copy is committed. wikisort linked against newlib
libm and GCC 16.1.0's soft-float rv32im/ilp32 libgcc through a local
linker script. Neither is committed. See the existing newlib and GCC
notices.
