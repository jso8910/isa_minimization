//! Deterministic block merge. See docs/block-rewriting.md.
//!
//! A window starts at a trampoline site ("slot") and covers later slots in the
//! same basic block, separated by at most `MAX_GAP` in-place words. Its first
//! slot branches to one merged body: each replacement in program order, the
//! in-place words copied between them, and a single return branch. Every
//! later slot keeps its own standalone trampoline, so any entry into the
//! middle of the window (an indirect jump, or the fallthrough after a
//! conditional first slot is not taken) still runs correct code.
use crate::{
    arm32::flow,
    bdd::{Bdd, Id},
    lower::{Emit, branch},
    program::{Program, TEXT},
};
use std::ops::Range;
use tailor_core::liveness::Control;

/// Longest run of in-place words copied between two slots.
pub const MAX_GAP: usize = 2;
const PC: u64 = 1 << 15;

/// How `translate` replaces one site when it stands alone.
#[derive(Clone, Debug)]
pub enum Part {
    /// Executes in place: a legal word, a single-word substitute or a
    /// one-word recipe. Never a window slot.
    Copy(u32),
    /// Straight-line body that assumes predicate `cond` passed. A pair uses
    /// its word's condition. A learned recipe is entered unconditionally, so
    /// it uses AL. `pair` names the original word of an enumerated pair.
    Straight {
        body: Vec<u32>,
        cond: u32,
        pair: Option<u32>,
    },
    /// Constructive lowering of `word` with live-out set `live`.
    Lower { word: u32, live: u32 },
}

/// A merged body for the first slot of a window.
#[derive(Debug)]
pub struct Merged {
    pub words: Vec<u32>,
    /// Sites consumed, counted from the first slot. The last one is a slot.
    pub len: usize,
    pub slots: usize,
    /// Lower bound on fetches saved, against standalone trampolines, each
    /// time the first slot's replacement runs to completion.
    pub saved: u64,
    /// Original word and body offset of each enumerated pair in the body.
    pub pairs: Vec<(u32, usize)>,
}

/// Policy-independent candidates: maximal index ranges of at least two
/// instructions inside one basic block of the core CFG. Every instruction
/// only falls through and neither reads nor writes PC, so it can be copied to
/// another address. Only the first instruction of a range may be a leader.
/// The startup word at `TEXT` establishes SP and is never merged.
pub fn runs(p: &Program) -> Vec<Range<usize>> {
    let analysis = p.analysis();
    let graph = &analysis.graph;
    let code = p.code();
    let ok = |i: usize| {
        let x = &graph.instructions()[i];
        code[i].0 != TEXT && x.control == Control::Next && (x.reads | x.clobbers()) & PC == 0
    };
    let mut out = vec![];
    let mut i = 0;
    while i < code.len() {
        if !ok(i) {
            i += 1;
            continue;
        }
        let mut j = i + 1;
        while j < code.len()
            && ok(j)
            && analysis.blocks[j] == analysis.blocks[j - 1]
            && !graph.is_branch_target(j)
        {
            j += 1
        }
        if j - i >= 2 {
            out.push(i..j)
        }
        i = j
    }
    out
}

/// Number of sites, from a first slot, that a window could cover: it ends
/// before the first gap of more than `MAX_GAP` in-place words.
pub fn span(slot: impl Fn(usize) -> bool, len: usize) -> usize {
    let (mut end, mut gap) = (1, 0);
    for k in 1..len {
        if slot(k) {
            (end, gap) = (k + 1, 0)
        } else if gap == MAX_GAP {
            break;
        } else {
            gap += 1
        }
    }
    end
}

fn target(at: u32, w: u32) -> u32 {
    at.wrapping_add(8)
        .wrapping_add(((w << 8) as i32 >> 6) as u32)
}
fn is_branch(w: u32) -> bool {
    w >> 25 & 7 == 5
}
/// Register restored from its own private spill slot, or `None`.
fn restored(w: u32) -> Option<u32> {
    (0..15).find(|&k| k != 13 && w == Emit::slot(true, k, k))
}
fn spilled(w: u32) -> Option<u32> {
    (0..15).find(|&k| k != 13 && w == Emit::slot(false, k, k))
}

/// Remove the trailing return branch a standalone snippet at `at` ends with.
fn strip(mut words: Vec<u32>, at: u32, pc: u32) -> Option<Vec<u32>> {
    let last = at + 4 * (words.len() as u32).checked_sub(1)?;
    (words.pop()? == branch(14, last, pc + 4)).then_some(words)
}

struct Builder<'a> {
    b: &'a Bdd,
    l: Id,
    at: u32,
    words: Vec<u32>,
    /// Registers equal to their spill slot at the end of `words`: the
    /// trailing restore loads of an unconditional lowering. Cleared by
    /// anything else.
    reloaded: u32,
    saved: u64,
    pairs: Vec<(u32, usize)>,
}

impl Builder<'_> {
    fn pos(&self, extra: usize) -> u32 {
        self.at + 4 * (self.words.len() + extra) as u32
    }
    fn lower(&self, pc: u32, at: u32, word: u32, live: u32, guard: bool) -> Option<Vec<u32>> {
        Emit::new(self.b, self.l, pc, at, false)
            .with_live(live)
            .lower_with_guard(word, guard)
            .ok()
    }
    /// Record the trailing restore run of the words just appended.
    fn note_restores(&mut self, start: usize) {
        self.reloaded = 0;
        let mut i = self.words.len();
        while i > start
            && let Some(k) = restored(self.words[i - 1])
        {
            self.reloaded |= 1 << k;
            i -= 1
        }
        // A branch into the run, or to its end, could bypass a reload.
        let (lo, hi) = (self.pos(0) - 4 * (self.words.len() - i) as u32, self.pos(0));
        for (j, &w) in self.words.iter().enumerate() {
            let t = target(self.at + 4 * j as u32, w);
            if is_branch(w) && t > lo && t <= hi {
                self.reloaded = 0
            }
        }
    }
    /// Append a later slot after the buffered in-place words. Leave the
    /// builder unchanged and return false when the slot cannot join.
    fn append(&mut self, pc: u32, part: &Part, pending: &[u32]) -> bool {
        let base = self.pos(pending.len());
        let cond = match part {
            Part::Copy(_) => return false,
            Part::Straight { cond, .. } => *cond,
            Part::Lower { word, .. } => word >> 28,
        };
        if cond == 15 {
            return false;
        }
        // A conditional slot is skipped in place when its predicate fails.
        let skip = (cond != 14) as usize;
        let mut dropped = 0;
        let mut body = match part {
            Part::Copy(_) => unreachable!(),
            Part::Straight { body, .. } => {
                if !body.iter().all(|&x| flow::relocatable(x)) {
                    return false;
                }
                body.clone()
            }
            Part::Lower { word, live } => {
                let at = base + 4 * skip as u32;
                let Some(s) = self.lower(pc, at, *word, *live, false) else {
                    return false;
                };
                // Drop leading spill stores of registers the previous
                // lowering has just reloaded from the same slot: memory and
                // register already agree. Regenerate the snippet so later
                // words keep their encoded displacements after the removal.
                let reuse = if skip == 0 && pending.is_empty() {
                    self.reloaded
                } else {
                    0
                };
                let lead = s.iter().take_while(|&&x| spilled(x).is_some()).count();
                let drop = s[..lead]
                    .iter()
                    .filter(|&&x| reuse >> spilled(x).unwrap() & 1 != 0)
                    .count();
                let moved = at.wrapping_sub(4 * drop as u32);
                // No branch may target the leading spill run, whose words move.
                let regenerated = (drop > 0)
                    .then(|| self.lower(pc, moved, *word, *live, false))
                    .flatten()
                    .filter(|t| {
                        t.len() == s.len()
                            && t[..lead] == s[..lead]
                            && t.iter().enumerate().all(|(j, &x)| {
                                let off = target(moved + 4 * j as u32, x).wrapping_sub(moved);
                                !is_branch(x) || off >= 4 * lead as u32
                            })
                    });
                let s = match regenerated {
                    Some(t) => {
                        let kept = t
                            .iter()
                            .enumerate()
                            .filter(|&(j, &x)| j >= lead || reuse >> spilled(x).unwrap() & 1 == 0)
                            .map(|(_, &x)| x)
                            .collect::<Vec<_>>();
                        // The return keeps the displacement encoded at `moved`.
                        let n = kept.len() as u32 + drop as u32;
                        let mut kept = kept;
                        if kept.pop() != Some(branch(14, moved + 4 * (n - 1), pc + 4)) {
                            return false;
                        }
                        dropped = drop as u64;
                        Some(kept)
                    }
                    None => strip(s, at, pc),
                };
                match s {
                    Some(s) => s,
                    None => return false,
                }
            }
        };
        if skip == 1 {
            let jump = branch(cond ^ 1, base, base + 4 + 4 * body.len() as u32);
            if !self.b.test(self.l, jump) {
                return false;
            }
            body.insert(0, jump)
        } else {
            // Each unconditional later slot drops its entry branch and the
            // previous return. Conditional slots are counted as saving
            // nothing: the skip replaces the entry and the saved return
            // depends on the predicate.
            self.saved += 2
        }
        self.saved += dropped;
        self.words.extend(pending);
        let start = self.words.len();
        if let Part::Straight { pair: Some(w), .. } = part {
            self.pairs.push((*w, start + skip))
        }
        self.words.extend(body);
        if skip == 0 && matches!(part, Part::Lower { .. }) {
            self.note_restores(start)
        } else {
            self.reloaded = 0
        }
        true
    }
}

/// Greedily build the window that starts at `sites[0]`, a slot whose body is
/// placed at `at`. `guard` selects the guarded lowering for a first `Lower`
/// slot, exactly as `translate` decides for a standalone trampoline. Returns
/// `None` when fewer than two slots can be merged.
pub fn build(b: &Bdd, l: Id, at: u32, sites: &[(u32, Part)], guard: bool) -> Option<Merged> {
    let mut m = Builder {
        b,
        l,
        at,
        words: vec![],
        reloaded: 0,
        saved: 0,
        pairs: vec![],
    };
    let (pc0, first) = sites.first()?;
    match first {
        Part::Copy(_) => return None,
        Part::Straight { body, pair, .. } => {
            if !body.iter().all(|&x| flow::relocatable(x)) {
                return None;
            }
            if let Some(w) = pair {
                m.pairs.push((*w, 0))
            }
            m.words = body.clone()
        }
        Part::Lower { word, live } => {
            m.words = strip(m.lower(*pc0, at, *word, *live, guard)?, at, *pc0)?;
            if !guard {
                m.note_restores(0)
            }
        }
    }
    let (mut last, mut slots) = (0, 1);
    let mut pending = vec![];
    for (k, (pc, part)) in sites.iter().enumerate().skip(1) {
        if let Part::Copy(w) = part {
            if pending.len() == MAX_GAP {
                break;
            }
            pending.push(*w);
            continue;
        }
        if !m.append(*pc, part, &pending) {
            break;
        }
        pending.clear();
        (last, slots) = (k, slots + 1);
    }
    let ret = branch(14, m.pos(0), sites[last].0 + 4);
    if slots < 2 || !b.test(l, ret) {
        return None;
    }
    m.words.push(ret);
    Some(Merged {
        words: m.words,
        len: last + 1,
        slots,
        saved: m.saved,
        pairs: m.pairs,
    })
}
