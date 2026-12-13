# Validation on ARM

The [pipeline results](pipeline-results.md) give the matched pipeline
measurements, the single-cycle comparison, and the comparison with æSIP.


## Corrected core

The updated 32-bit Genus netlist preserves NZCV when a predicate fails and updates the flags when it passes. The previous netlist fails the same direct-core regression at the first `MOVNE` after a skipped `CMPNE`. Run `scripts/check-flags.sh` from the TAILOR root.

The no-multiply policy on the corrected core passed both the paired BDD proof across 312 output and state bits and an independent Yosys SAT miter. It mapped to 2,760.548 area units against a matched Yosys/ABC baseline of 9,188.704.

All [19 Embench designs](embench-corrected.csv) passed instruction legality, ELF replay, gate execution on the original and specialized cores, constrained hardware equivalence and repeatable remapping. The Rust suite passed 608 tests with 13 ignored. No finalist failed gate execution in this sweep.

| Corrected-core metric | Median | Range |
|---|---:|---:|
| Mapped area decrease from 9,188.704 | 46.24% | 2.11–82.55% |
| Gate cycles / original | 1.1554× | 1.0000–1.1927× |
| Absolute relative area prediction error | 9.93% | 1.68–41.53% |
| Absolute relative cycle prediction error | <0.001% | 0–1.30% |
| Optimization seconds including gate checks | 82.80 | 57.45–146.75 |

Area is measured in Yosys/ABC library units. Optimization time excludes replay. The corrected baselines fetched fewer instructions in eight programs. For example, `qrduino` dropped from 2,911,233 to 2,904,973 fetches and `sglib-combined` dropped from 3,015,008 to 2,977,932. Three selected STOKE sites appeared in `md5sum`. The corrected sweep used 599 searches and recorded eight local cost improvements. The ablations below belong to the earlier sweep.

To reproduce, set `EMBENCH` to the credited checkout and run from the branch root. Choose fresh paths for both the output directory and database. The parallel worker order can affect the recipes available to each search.

```sh
CAP=1.2 BUDGET=360 JOBS=4 OUT=bench-results/corrected \
  DATABASE=bench-results/corrected.json scripts/embench.sh \
  qrduino sglib-combined wikisort picojpeg \
  $(ls "$EMBENCH/src" | grep -vE '^(qrduino|sglib-combined|wikisort|picojpeg)$')
cargo run --locked --example embench_summary -- bench-results/corrected --full-only
```

## Earlier core with software flag guards

The following results use revision `2900de3` and the older netlist. The historical CSV and ablations include the software workaround for conditional flag writes.

All [19 selected designs](embench.csv) passed static legality, ELF replay, original and specialized gate execution, constrained hardware equivalence and reproducible remapping. A final replay of all 19 with the current release binary repeated the checks except gate simulation. The Rust suite passed 608 tests with 13 ignored.

| Full run metric | Median | Range |
|---|---:|---:|
| Mapped area decrease from 9,187.108 | 46.51% | 1.82–82.64% |
| Gate cycles / original | 1.166× | 1.0001–1.1965× |
| Absolute relative area prediction error | 9.51% | 1.41–40.31% |
| Absolute relative cycle prediction error | 0.005% | 0–1.30% |
| Candidates evaluated | 3,427 | 1,569–5,704 |
| Optimization seconds including gate checks | 91.14 | 44.38–170.99 |

Prediction errors compare the winner's forecast with its measured value. Timing excludes the separate verification command and includes reuse of compiled original models. These are cell areas before placement and routing.

Of 596 scheduled searches, 15 improved a local cost. Only four sites in the final winners used STOKE, across huffbench, md5sum and qrduino. Compared with search disabled, full runs yielded smaller mapped area in seven cases, equal area in seven and larger area in five. Against frequency scheduling the counts were six, eight and five. Most savings therefore cannot be attributed to STOKE. The comparison does not establish a winning scheduler.

## Reproduce the earlier comparison

Use revision `2900de3` with `EMBENCH` pointing to the [credited checkout](attribution.md#embench-programs-and-harness). Use fresh output directories and a fresh database.

```sh
cargo fmt --check
cargo test --locked
bash tests/arm32_rewrite_e2e.sh "$PWD/target/assembly-test"
export CAP=1.2 BUDGET=240
JOBS=4 BUDGET=360 DATABASE=bench-results/final.json OUT=bench-results/final scripts/embench.sh
JOBS=2 GATES=0 COLD=1 SEARCHES=0 OUT=bench-results/control scripts/embench.sh
JOBS=2 GATES=0 COLD=1 SCHEDULE=frequency OUT=bench-results/frequency scripts/embench.sh
cargo run --locked --example embench_summary >docs/embench.csv
```

The CSV records the 19 applications individually. Full runs select minimum mapped area within 1.2× baseline fetches, use seed 42 and share new search observations across parallel jobs. Both comparisons use independent cold runs, 240 s budgets in this experiment and interpreter counts. They retain legality, software replay, equivalence and remapping checks. Only full runs require gate execution. The worker order, wall-clock deadlines and database contents affect results. These exploratory comparisons combine several differences in run conditions.

## Focused checks

- The field compiler's XOR against TAILOR's expanded arraysum encoding set was empty. All 934,801,140 words survived the ARM base intersection. This particular candidate misses 27,082 fallback encodings, so `inspect` reports it as uncertified.
- The multiplier test found a wide product for a short multiply and rejected a live upper-register clobber. A separate Yosys SAT miter proved the no-multiply specialization. It retained 1,820 of 3,796 cells and mapped to 2,727.830 area units. The supplied Genus figure of 1,658 corresponds to a different policy and synthesis flow. Genus was unavailable here.
- On `nettle-sha256` with `isa/no-rotate-bit6.json`, deterministic lowering fetched 3,873,014 words. Two learned sites reduced this to 3,840,418 and static instructions from 1,734 to 1,698. Use `rewrite` with an empty database, first with `--searches 0`, then with `--steps 25000`, then with `--searches 0` again. Replay reproduced the loadable bytes and both gate runs on the original core passed. A one-bit edit to a selected recipe failed verification.
- The assembly test exercised source grouping, scratch lowering, newlib relinking and a two-instruction replacement for in-place MVN. Cargo tests also exercised a register-renamed template hit with a new Z3 proof.

## Failures and limits

Initial gate tests exposed incorrect conditional flag handling on the original core. The earlier compiler guarded affected instructions. A variable-length carry capture also caused cycle differences in some rewrites. It now uses ADC. In the subsequent sweep, `qrduino` trial 32 exceeded the simulated cycle bound. It was discarded. Trial 30 passed. The cause of the discarded trial remains unresolved.

The sweep spanned development builds, including generalization of the OR implication check and scratch vocabulary. Saved results are evidence for those selected programs. Fresh searches can pick different winners. Gate tests cover the supplied inputs. No result establishes a global optimum or equivalence for every C program.

## Single ELF pipeline

All 19 saved corrected-core designs replayed with `verify --no-rtl`. These checks covered ELF legality and execution, constrained hardware equivalence and byte-identical remapping. Fresh `matmult-int`, `md5sum` and `qrduino` optimizations with cold caches also passed original and specialized gate execution and full replay at the 1.2× cap. The no-multiply policy reproduced the saved commented netlist and passed the independent Yosys SAT miter. The Icarus conditional-flags test passed on the supplied netlist.

The Rust suite passed 169 tests. The multiply differential test checks live NZCV and register results across short and long, signed and unsigned, accumulate and flag-setting forms. The exported maximal field candidate was byte-identical before and after removing the legacy assembly metadata.

At `a685009`, the original `arm32_optimize` example generated an arraysum candidate and netlist. The `arm32_rewrite_e2e.sh` test exercised the archived assembly pipeline.
