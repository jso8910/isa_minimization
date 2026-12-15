//! Translation leaves original data and branch targets in place. An expansion
//! costs one branch to a snippet plus the snippet and its return branch.
use crate::database::{Book, Recipe};
use crate::window::{self, Part};
use crate::{
    arm::{Frequency, Run, imm},
    bdd::{Bdd, Id},
    lower::{Emit, branch},
    program::{EXTRA, Program, TEXT},
    superopt::{self, Pair},
};
use anyhow::{Result, ensure};
use std::path::Path;

pub struct Plan {
    pub patches: Vec<(u32, u32)>,
    pub extra: Vec<u32>,
    pub virtualized: bool,
    // Text index and snippet offset for each enumerated pair.
    pub learned: Vec<Recipe>,
    pairs: Vec<(usize, usize)>,
    /// Original word and snippet offset of each pair copied into a merged body.
    merged_pairs: Vec<(u32, usize)>,
    /// Merged windows and the slots they cover.
    pub windows: usize,
    pub window_slots: usize,
}
impl Plan {
    /// Tie the arithmetic proof to bytes reread from the final ELF. Check
    /// both branches as well as the predicate on the original entry.
    pub fn audit(&self, p: &Program, q: &Program, out: &Path, timeout: u64) -> Result<()> {
        ensure!(
            q.bytes == p.patched(&self.patches, &self.extra)?,
            "rewritten ELF differs from certified plan"
        );
        let mut selected = std::collections::BTreeSet::new();
        for &(index, off) in &self.pairs {
            let (pc, w) = p.code()[index];
            let at = EXTRA + 4 * off as u32;
            ensure!(q.code()[index] == (pc, branch(w >> 28, pc, at)));
            ensure!(q.extra[off + 2] == branch(14, at + 8, pc + 4));
            selected.insert((w, [q.extra[off], q.extra[off + 1]]));
        }
        // A merged body has no entry or return per pair. The bytes are tied
        // to the plan above, so prove the copied pair words as they stand.
        for &(w, off) in &self.merged_pairs {
            selected.insert((w, [q.extra[off], q.extra[off + 1]]));
        }
        // A persisted record is only a hint. Verify the instantiated words
        // under this ELF's own liveness before publishing or replaying it.
        let end = std::time::Instant::now() + std::time::Duration::from_secs(timeout);
        let mut checked = std::collections::HashSet::new();
        for r in &self.learned {
            if checked.insert((r.word, r.live, &r.body)) {
                ensure!(
                    crate::stoke_arm::verified(r.word, &r.body, r.live, end),
                    "STOKE proof failed for {:08x}",
                    r.word
                );
            }
        }
        superopt::prove(out, &selected, timeout)
    }
    pub fn pair_count(&self) -> usize {
        self.pairs.len()
    }

    pub fn save(&self, p: &Program, out: &Path) -> Result<Program> {
        let path = out.join("application_rewritten.elf");
        std::fs::write(&path, p.patched(&self.patches, &self.extra)?)?;
        Program::load(&path)
    }
}
pub fn validate(p: &Program, b: &Bdd, l: Id) -> Result<()> {
    for &(pc, w) in p.code() {
        ensure!(b.test(l, w), "illegal instruction {w:08x} at {pc:x}")
    }
    for (i, &w) in p.extra.iter().enumerate() {
        ensure!(b.test(l, w), "illegal snippet word {w:08x} at +{:x}", i * 4)
    }
    Ok(())
}
// All alternatives have the same architectural effects, including carry.
// Commuting operands is allowed only for an unshifted register operand.
pub fn single(b: &Bdd, l: Id, w: u32) -> Option<u32> {
    let cc = w & 0xf0000000;
    let accept = |x| b.test(l, x).then_some(x);
    if w & 0x0ffffff0 == 0x012fff10 {
        return accept(cc | 0x1a0f000 | (w & 15));
    }
    let op = w >> 21 & 15;
    if w & 0xe000000 == 0x2000000 {
        let k = imm(w);
        for alt in [false, true] {
            let (new, val) = if !alt {
                (op, k)
            } else {
                match op {
                    13 | 15 | 0 | 14 => (op ^ if op == 0 || op == 14 { 14 } else { 2 }, !k),
                    2 | 4 if w & 0x100000 == 0 => (6 - op, k.wrapping_neg()),
                    _ => continue,
                }
            };
            for r in 0..16 {
                let v = val.rotate_left(2 * r);
                if v > 255 {
                    continue;
                }
                if w & 0x100000 != 0
                    && matches!(op, 0 | 1 | 8 | 9 | 12..=15)
                    && (alt || ((r == 0) != (w & 0xf00 == 0)))
                {
                    continue;
                }
                let x = (w & !0x1e00fff) | (new << 21) | (r << 8) | v;
                if b.test(l, x) {
                    return Some(x);
                }
            }
        }
    }
    if w & 0xe000ff0 == 0 && matches!(op, 0 | 1 | 4 | 5 | 8 | 9 | 11 | 12) {
        return accept((w & !0xf000f) | ((w & 15) << 16) | (w >> 16 & 15));
    }
    if w & 0x0fc000f0 == 0x90 && w >> 16 & 15 != w >> 8 & 15 {
        return accept((w & !0xf0f) | ((w & 15) << 8) | (w >> 8 & 15));
    }
    None
}
/// The same priority order drives search costs, STOKE scheduling and emission.
pub enum Replacement<'a> {
    Keep,
    Single(u32),
    Learned(&'a Recipe),
    Pair([u32; 2]),
    Lower,
}

pub fn choose<'a>(
    w: u32,
    live: u32,
    b: &Bdd,
    legal: Id,
    book: &'a Book,
    pair: impl FnOnce() -> Option<[u32; 2]>,
) -> Replacement<'a> {
    if b.test(legal, w) {
        Replacement::Keep
    } else if let Some(word) = single(b, legal, w) {
        Replacement::Single(word)
    } else if let Some(recipe) = book.get(w, live, b, legal) {
        Replacement::Learned(recipe)
    } else if let Some(pair) = pair() {
        Replacement::Pair(pair)
    } else {
        Replacement::Lower
    }
}

/// The standalone choice for one site, as a window part.
fn part(w: u32, live: u32, replacement: &Replacement<'_>) -> Part {
    match replacement {
        Replacement::Keep => Part::Copy(w),
        Replacement::Single(x) => Part::Copy(*x),
        Replacement::Learned(r) if r.body.len() == 1 => Part::Copy(r.body[0]),
        Replacement::Learned(r) => Part::Straight {
            body: r.body.clone(),
            cond: 14,
            pair: None,
        },
        Replacement::Pair(pair) => Part::Straight {
            body: pair.to_vec(),
            cond: w >> 28,
            pair: Some(w),
        },
        Replacement::Lower => Part::Lower { word: w, live },
    }
}

fn translate(p: &Program, b: &Bdd, l: Id, book: &Book, virt: bool, merge: bool) -> Result<Plan> {
    let mut plan = Plan {
        patches: vec![],
        extra: vec![],
        virtualized: virt,
        pairs: vec![],
        learned: vec![],
        merged_pairs: vec![],
        windows: 0,
        window_slots: 0,
    };
    let live = &p.analysis().live_out;
    let code = p.code();
    let choices: Vec<_> = code
        .iter()
        .enumerate()
        .map(|(index, &(_, w))| {
            if virt {
                Replacement::Lower
            } else {
                choose(w, live[index], b, l, book, || {
                    superopt::select(&superopt::enumerate(w), b, l)
                })
            }
        })
        .collect();
    // End of the candidate run containing each index. Virtual images never merge.
    let mut run_end = vec![0; code.len()];
    if merge && !virt {
        for run in window::runs(p) {
            for i in run.clone() {
                run_end[i] = run.end
            }
        }
    }
    // Sites before this index belong to an earlier window and cannot start one.
    let mut next_start = 0;
    for (index, &(pc, w)) in code.iter().enumerate() {
        let at = EXTRA + plan.extra.len() as u32 * 4;
        let replacement = &choices[index];
        match replacement {
            Replacement::Keep => continue,
            Replacement::Single(word) => {
                plan.patches.push((pc, *word));
                continue;
            }
            Replacement::Learned(r) if r.body.len() == 1 => {
                let mut chosen = (*r).clone();
                chosen.live = live[index];
                plan.learned.push(chosen);
                plan.patches.push((pc, r.body[0]));
                continue;
            }
            _ => (),
        }
        // Preserve the predicate on the entry branch. The body may use AL.
        // A learned recipe is always entered unconditionally.
        let learned = matches!(replacement, Replacement::Learned(_));
        if !virt && !learned {
            ensure!(pc != TEXT || w == 0xe3a0d401, "unexpected startup");
        }
        let predicated = branch(w >> 28, pc, at);
        let guard = !virt && !learned && !b.test(l, predicated);
        let jump = if virt || guard || learned {
            branch(14, pc, at)
        } else {
            predicated
        };
        if !learned {
            ensure!(b.test(l, jump), "entry branch forbidden");
        }

        if index >= next_start && run_end[index] > index + 1 {
            let slot = |i: usize| {
                !matches!(choices[i], Replacement::Keep | Replacement::Single(_))
                    && !matches!(&choices[i], Replacement::Learned(r) if r.body.len() == 1)
            };
            let n = window::span(|k| slot(index + k), run_end[index] - index);
            let mut sites: Vec<_> = (index..index + n)
                .map(|i| (code[i].0, part(code[i].1, live[i], &choices[i])))
                .collect();
            // The first slot enters exactly as its standalone trampoline
            // would. A pair behind an illegal predicated entry is lowered.
            if guard && matches!(replacement, Replacement::Pair(_)) {
                sites[0].1 = Part::Lower {
                    word: w,
                    live: live[index],
                }
            }
            if let Some(m) = window::build(b, l, at, &sites, guard) {
                if let Replacement::Learned(r) = replacement {
                    let mut chosen = (*r).clone();
                    chosen.live = live[index];
                    plan.learned.push(chosen);
                }
                let off = plan.extra.len();
                plan.merged_pairs
                    .extend(m.pairs.iter().map(|&(w, o)| (w, off + o)));
                plan.patches.push((pc, jump));
                plan.extra.extend(&m.words);
                plan.windows += 1;
                plan.window_slots += m.slots;
                next_start = index + m.len;
                continue;
            }
        }

        match replacement {
            Replacement::Learned(r) => {
                let mut chosen = (*r).clone();
                chosen.live = live[index];
                plan.learned.push(chosen);
                plan.patches.push((pc, jump));
                plan.extra.extend(&r.body);
                plan.extra
                    .push(branch(14, at + r.body.len() as u32 * 4, pc + 4));
                continue;
            }
            Replacement::Pair(pair) if !guard => {
                plan.patches.push((pc, jump));
                plan.pairs.push((index, plan.extra.len()));
                plan.extra.extend(pair);
                plan.extra.push(branch(14, at + 8, pc + 4));
                continue;
            }
            _ => (),
        }
        let words = Emit::new(b, l, pc, at, virt)
            .with_live(live[index])
            .lower_with_guard(w, guard)?;
        plan.patches.push((pc, jump));
        plan.extra.extend(words)
    }
    Ok(plan)
}
/// `merge` enables block merging (docs/block-rewriting.md). Without it the
/// output is the per-instruction translation.
pub fn rewrite(p: &Program, b: &Bdd, l: Id, book: &Book, merge: bool) -> Result<Plan> {
    translate(p, b, l, book, false, merge).or_else(|_| translate(p, b, l, book, true, merge))
}
// Reuse one expansion per distinct instruction word and cost it at its
// measured frequency. Predicated instructions count on both taken paths.
pub struct Group {
    pub word: u32,
    pub live: u32,
    pub frequency: Frequency,
    sites: usize,
    pairs: Vec<Pair>,
}

impl Group {
    pub fn replacement<'a>(&self, b: &Bdd, legal: Id, book: &'a Book) -> Replacement<'a> {
        choose(self.word, self.live, b, legal, book, || {
            superopt::select(&self.pairs, b, legal)
        })
    }
}

pub fn expansion(w: u32, live: u32, b: &Bdd, l: Id) -> Option<usize> {
    Emit::new(b, l, TEXT + 4, EXTRA, false)
        .with_live(live)
        .lower_with_guard(w, !b.test(l, branch(w >> 28, TEXT + 4, EXTRA)))
        .ok()
        .map(|s| s.len())
}
/// Cost of a policy under which the program cannot be translated at all.
/// Maximal values rank it last without an extra field in the search.
pub const INFEASIBLE: (u64, usize) = (u64::MAX, usize::MAX);

/// Whole-image virtualization replaces every word, including legal ones, and
/// enters each body through an unconditional branch. Try the real emitter:
/// the program may not need every encoding in the fixed basis. The probe
/// address makes this an estimate. Translation rechecks each actual address.
fn virtualizable(profile: &[Group], b: &Bdd, l: Id) -> bool {
    let pc = TEXT + 4;
    b.test(l, branch(14, pc, EXTRA))
        && profile.iter().all(|group| {
            Emit::new(b, l, pc, EXTRA, true)
                .lower_with_guard(group.word, false)
                .is_ok()
        })
}

/// Estimated fetches and static words, or `INFEASIBLE`.
pub fn estimate(profile: &Profile, b: &Bdd, l: Id, book: &Book) -> (u64, usize) {
    let groups = &profile.groups;
    // Snippets return, and may be entered, through unconditional branches.
    let linkable = b.test(l, branch(14, TEXT + 4, EXTRA)) && b.test(l, branch(14, EXTRA, TEXT + 4));
    let mut cycles = 0;
    let mut size = 0;
    let choices: Vec<_> = groups.iter().map(|g| g.replacement(b, l, book)).collect();
    // Static words per site of each group, used to swap in a merged body.
    let mut site_words = vec![1; groups.len()];
    for ((group, choice), words) in groups.iter().zip(&choices).zip(&mut site_words) {
        let count = group.frequency;
        let extra = match choice {
            Replacement::Keep | Replacement::Single(_) => 0,
            Replacement::Learned(r) => {
                if r.body.len() > 1 && !linkable {
                    return INFEASIBLE;
                }
                let fetched = r.cost();
                cycles += count.fetched + count.taken * (fetched - 1);
                size += group.sites * fetched as usize;
                *words = fetched as usize;
                continue;
            }
            Replacement::Pair(_) if !linkable => return INFEASIBLE,
            // `translate` emits the pair only behind a legal predicated entry
            // branch. Otherwise it uses the guarded lowering, so cost that.
            Replacement::Pair(_) if b.test(l, branch(group.word >> 28, TEXT + 4, EXTRA)) => 3,
            Replacement::Pair(_) | Replacement::Lower => {
                match expansion(group.word, group.live, b, l) {
                    Some(words) => words,
                    // Treat a native lowering failure as whole-image virtualization,
                    // even when the instruction is cold.
                    None => {
                        if !virtualizable(groups, b, l) {
                            return INFEASIBLE;
                        }
                        return groups.iter().fold((0, 0), |(cycles, size), g| {
                            (
                                cycles + 22 * g.frequency.fetched + g.frequency.loop_extra,
                                size + 26 * g.sites,
                            )
                        });
                    }
                }
            }
        };
        cycles += count.fetched;
        if extra != 0 {
            cycles += count.taken * extra as u64 + count.loop_extra
        }
        size += group.sites * (1 + extra);
        *words = 1 + extra;
    }
    // Replay `translate`'s greedy window choice at the probe address. The
    // body replaces the first slot's trampoline. Its saving is a lower bound
    // per traversal, charged only when the first slot's replacement runs:
    // `taken` times behind a predicated or guarded entry, every fetch for an
    // unconditionally entered recipe.
    let slot = |g: usize| {
        !matches!(choices[g], Replacement::Keep | Replacement::Single(_))
            && !matches!(&choices[g], Replacement::Learned(r) if r.body.len() == 1)
    };
    for run in &profile.runs {
        let mut i = 0;
        while i < run.len() {
            let first = &run[i];
            let g = first.group;
            if !slot(g) || i + 1 == run.len() {
                i += 1;
                continue;
            }
            let n = window::span(|k| slot(run[i + k].group), run.len() - i);
            let mut sites: Vec<_> = run[i..i + n]
                .iter()
                .map(|s| {
                    let x = &groups[s.group];
                    (s.pc, part(x.word, x.live, &choices[s.group]))
                })
                .collect();
            let word = groups[g].word;
            let learned = matches!(choices[g], Replacement::Learned(_));
            let guard = !learned && !b.test(l, branch(word >> 28, TEXT + 4, EXTRA));
            if guard && matches!(choices[g], Replacement::Pair(_)) {
                sites[0].1 = Part::Lower {
                    word,
                    live: groups[g].live,
                }
            }
            match window::build(b, l, EXTRA, &sites, guard) {
                Some(m) => {
                    let runs = if learned {
                        first.frequency.fetched
                    } else {
                        first.frequency.taken
                    };
                    cycles = cycles.saturating_sub(runs * m.saved);
                    size = size + 1 + m.words.len() - site_words[g];
                    i += m.len
                }
                None => i += 1,
            }
        }
    }
    (cycles, size)
}

/// One executed site of a merge candidate run.
pub struct Site {
    group: usize,
    pc: u32,
    frequency: Frequency,
}

/// Per-word groups for the cost model, plus the candidate runs of
/// `window::runs` when block merging is enabled.
pub struct Profile {
    pub groups: Vec<Group>,
    runs: Vec<Vec<Site>>,
}

impl From<Vec<Group>> for Profile {
    fn from(groups: Vec<Group>) -> Self {
        Self {
            groups,
            runs: vec![],
        }
    }
}

pub fn profile(p: &Program, run: &Run, merge: bool) -> Profile {
    let mut map = std::collections::BTreeMap::new();
    let live = &p.analysis().live_out;
    for (&(pc, w), &live) in p.code().iter().zip(live) {
        let group = map.entry((w, live)).or_insert_with(|| Group {
            word: w,
            live,
            frequency: Frequency::default(),
            sites: 0,
            pairs: superopt::enumerate(w),
        });
        let c = run.counts[(pc - TEXT) as usize / 4];
        group.frequency.fetched += c.fetched;
        group.frequency.taken += c.taken;
        group.frequency.loop_extra += c.loop_extra;
        group.sites += 1
    }
    let index: std::collections::BTreeMap<_, _> =
        map.keys().enumerate().map(|(i, &k)| (k, i)).collect();
    let runs = if merge {
        window::runs(p)
            .into_iter()
            .map(|r| {
                r.map(|i| {
                    let (pc, w) = p.code()[i];
                    Site {
                        group: index[&(w, live[i])],
                        pc,
                        frequency: run.counts[(pc - TEXT) as usize / 4],
                    }
                })
                .collect()
            })
            .collect()
    } else {
        vec![]
    };
    Profile {
        groups: map.into_values().collect(),
        runs,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lower;

    fn group(word: u32) -> Group {
        Group {
            word,
            live: 0xffff,
            frequency: Frequency {
                fetched: 10,
                taken: 10,
                loop_extra: 0,
            },
            sites: 1,
            pairs: superopt::enumerate(word),
        }
    }
    // LDMIA sp!, {sp, pc} writes both control destinations, so only the
    // private register bank can lower it.
    const VIRTUAL_ONLY: u32 = 0xe8bd_8000 | 1 << 13;

    #[test]
    fn fallback_cost_requires_a_legal_virtual_image() {
        let mut b = Bdd::new();
        let basis = lower::basis(&mut b);
        let book = Book::default();
        let profile = Profile::from(vec![group(VIRTUAL_ONLY), group(0xe080_1002)]);
        assert!(expansion(VIRTUAL_ONLY, 0xffff, &b, basis).is_none());
        // Basis-preserving policies keep the established fallback charge.
        assert_eq!(estimate(&profile, &b, basis, &book), (440, 52));

        // Removing word loads breaks every virtual register read.
        let load = b.cube(0x0c50_0000, 0x0410_0000);
        let keep = b.not(load);
        let legal = b.and(basis, keep);
        assert_eq!(estimate(&profile, &b, legal, &book), INFEASIBLE);

        // A missing basis word the program never needs is not a failure.
        let byte_store = b.cube(0x0c50_0000, 0x0440_0000);
        let keep = b.not(byte_store);
        let legal = b.and(basis, keep);
        assert_ne!(legal, basis);
        assert_eq!(estimate(&profile, &b, legal, &book), (440, 52));
    }

    #[test]
    fn snippets_require_unconditional_branches() {
        let mut b = Bdd::new();
        // ADD r1, r0, #0x101 needs two immediates and a trampoline.
        let word = 0xe280_1f41;
        let exact = b.cube(u32::MAX, word);
        let legal = b.not(exact);
        let profile = Profile::from(vec![group(word)]);
        let book = Book::default();
        assert!(matches!(
            profile.groups[0].replacement(&b, legal, &book),
            Replacement::Pair(_)
        ));
        assert_ne!(estimate(&profile, &b, legal, &book), INFEASIBLE);
        let jump = b.cube(0xff00_0000, 0xea00_0000);
        let keep = b.not(jump);
        let legal = b.and(legal, keep);
        assert_eq!(estimate(&profile, &b, legal, &book), INFEASIBLE);
    }

    #[test]
    fn guarded_pairs_cost_the_guarded_lowering() {
        let mut b = Bdd::new();
        // ADDHI r1, r0, #0x101 with BHI excluded: `translate` cannot enter
        // the pair conditionally, so it emits the guarded lowering.
        let word = 0x8280_1f41;
        let exact = b.cube(u32::MAX, word);
        let bhi = b.cube(0xff00_0000, 0x8a00_0000);
        let barred = b.or(exact, bhi);
        let legal = b.not(barred);
        let profile = Profile::from(vec![group(word)]);
        let book = Book::default();
        assert!(matches!(
            profile.groups[0].replacement(&b, legal, &book),
            Replacement::Pair(_)
        ));
        let words = expansion(word, 0xffff, &b, legal).unwrap();
        assert!(words > 3);
        assert_eq!(
            estimate(&profile, &b, legal, &book),
            (10 + 10 * words as u64, 1 + words)
        );
    }

    // Adjacent multiplies, a copied word, a conditional slot, and an
    // indirect jump to the second slot. The CFG cannot see that target, so
    // the window spans it and the slot's own trampoline must handle it.
    const WINDOW_C: &str = r#"
volatile unsigned result;
int window(int a, int b, int sel);
__asm__(
    ".text\n.align 2\n.global window\n.type window, %function\nwindow:\n"
    "  push {r4, r5, lr}\n"
    "  mov r3, r0\n"
    "  adr r12, 2f\n"
    "  cmp r2, #0\n"
    "  bxne r12\n"
    "  mul r3, r0, r1\n"
    "  add r3, r3, #7\n"
    "2:mul r4, r3, r1\n"
    "  mul r5, r4, r0\n"
    "  eor r3, r3, r5\n"
    "  cmp r3, r4\n"
    "  mulgt r4, r5, r1\n"
    "  mul r0, r4, r3\n"
    "  eor r0, r0, r5\n"
    "  pop {r4, r5, pc}\n");
int main(void) {
    unsigned acc = 0;
    for (int i = 0; i < 64; i++)
        acc = acc * 31 + (unsigned)window(i * 13 + 1, i ^ 0x55, i & 1);
    result = acc;
    return 0;
}
"#;

    #[test]
    fn merged_windows_match_unmerged_execution_and_estimate() -> Result<()> {
        let dir = std::env::temp_dir().join(format!("tailor-window-{}", std::process::id()));
        std::fs::create_dir_all(&dir)?;
        let source = dir.join("window.c");
        std::fs::write(&source, WINDOW_C)?;
        let p = crate::program::compile(&source, &dir, 60)?;
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(60);
        let original = crate::arm::run(&p, 10_000_000, deadline)?;
        assert_eq!(original.status, 0);

        // Every encoding except MUL/MLA is legal.
        let mut b = Bdd::new();
        let mul = b.cube(0x0fc0_00f0, 0x0000_0090);
        let legal = b.not(mul);
        let book = Book::default();
        let mut runs = vec![];
        for merge in [false, true] {
            let plan = rewrite(&p, &b, legal, &book, merge)?;
            assert!(!plan.virtualized);
            let out = dir.join(if merge { "on" } else { "off" });
            std::fs::create_dir_all(&out)?;
            let q = plan.save(&p, &out)?;
            validate(&q, &b, legal)?;
            let run = crate::arm::run(&q, 10_000_000, deadline)?;
            assert!(original.same(&run), "merge={merge} changed behavior");
            // The estimate's static size is exactly the emitted image.
            let estimate = estimate(&profile(&p, &original, merge), &b, legal, &book);
            assert_eq!(estimate.1, q.code().len() + q.extra.len(), "merge={merge}");
            if merge {
                // One window covering the indirect target and the slots after it.
                assert_eq!(plan.windows, 1);
                assert!(plan.window_slots >= 4, "{}", plan.window_slots);
            } else {
                assert_eq!(plan.windows, 0);
            }
            runs.push((plan, run, estimate));
        }
        let (off, on) = (&runs[0], &runs[1]);
        // Later slots keep their own entries: the same sites are patched.
        let pcs = |p: &Plan| p.patches.iter().map(|x| x.0).collect::<Vec<_>>();
        assert_eq!(pcs(&off.0), pcs(&on.0));
        // The estimated saving is sound: never more than the measured one.
        let measured = off.1.cycles - on.1.cycles;
        let estimated = off.2.0 - on.2.0;
        assert!(
            estimated > 0 && estimated <= measured,
            "{estimated} > {measured}"
        );
        std::fs::remove_dir_all(&dir)?;
        Ok(())
    }
}
