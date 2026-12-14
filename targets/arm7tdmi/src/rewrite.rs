//! Translation leaves original data and branch targets in place. An expansion
//! costs one branch to a snippet plus the snippet and its return branch.
use crate::database::{Book, Recipe};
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

fn translate(p: &Program, b: &Bdd, l: Id, book: &Book, virt: bool) -> Result<Plan> {
    let mut plan = Plan {
        patches: vec![],
        extra: vec![],
        virtualized: virt,
        pairs: vec![],
        learned: vec![],
    };
    let live = &p.analysis().live_out;
    for (index, &(pc, w)) in p.code().iter().enumerate() {
        let at = EXTRA + plan.extra.len() as u32 * 4;
        let replacement = if virt {
            Replacement::Lower
        } else {
            choose(w, live[index], b, l, book, || {
                superopt::select(&superopt::enumerate(w), b, l)
            })
        };
        match replacement {
            Replacement::Keep => continue,
            Replacement::Single(word) => {
                plan.patches.push((pc, word));
                continue;
            }
            Replacement::Learned(r) => {
                let mut chosen = r.clone();
                chosen.live = live[index];
                plan.learned.push(chosen);
                if r.body.len() == 1 {
                    plan.patches.push((pc, r.body[0]));
                } else {
                    plan.patches.push((pc, branch(14, pc, at)));
                    plan.extra.extend(&r.body);
                    plan.extra
                        .push(branch(14, at + r.body.len() as u32 * 4, pc + 4));
                }
                continue;
            }
            Replacement::Pair(_) | Replacement::Lower => (),
        }

        // Preserve the predicate on the entry branch. The body may use AL.
        if !virt {
            ensure!(pc != TEXT || w == 0xe3a0d401, "unexpected startup");
        }
        let predicated = branch(w >> 28, pc, at);
        let guard = !virt && !b.test(l, predicated);
        let jump = if virt || guard {
            branch(14, pc, at)
        } else {
            predicated
        };
        ensure!(b.test(l, jump), "entry branch forbidden");
        if !guard && let Replacement::Pair(pair) = replacement {
            plan.patches.push((pc, jump));
            plan.pairs.push((index, plan.extra.len()));
            plan.extra.extend(pair);
            plan.extra.push(branch(14, at + 8, pc + 4));
            continue;
        }
        let words = Emit::new(b, l, pc, at, virt)
            .with_live(live[index])
            .lower_with_guard(w, guard)?;
        plan.patches.push((pc, jump));
        plan.extra.extend(words)
    }
    Ok(plan)
}
pub fn rewrite(p: &Program, b: &Bdd, l: Id, book: &Book) -> Result<Plan> {
    translate(p, b, l, book, false).or_else(|_| translate(p, b, l, book, true))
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
pub fn estimate(profile: &[Group], b: &Bdd, l: Id, book: &Book) -> (u64, usize) {
    let mut cycles = 0;
    let mut size = 0;
    for group in profile {
        let count = group.frequency;
        let extra = match group.replacement(b, l, book) {
            Replacement::Keep | Replacement::Single(_) => 0,
            Replacement::Learned(r) => {
                let fetched = r.cost();
                cycles += count.fetched + count.taken * (fetched - 1);
                size += group.sites * fetched as usize;
                continue;
            }
            Replacement::Pair(_) => 3,
            Replacement::Lower => match expansion(group.word, group.live, b, l) {
                Some(words) => words,
                // Treat a native lowering failure as whole-image virtualization,
                // even when the instruction is cold.
                None => {
                    return profile.iter().fold((0, 0), |(cycles, size), g| {
                        (
                            cycles + 22 * g.frequency.fetched + g.frequency.loop_extra,
                            size + 26 * g.sites,
                        )
                    });
                }
            },
        };
        cycles += count.fetched;
        if extra != 0 {
            cycles += count.taken * extra as u64 + count.loop_extra
        }
        size += group.sites * (1 + extra)
    }
    (cycles, size)
}
pub fn profile(p: &Program, run: &Run) -> Vec<Group> {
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
    map.into_values().collect()
}
