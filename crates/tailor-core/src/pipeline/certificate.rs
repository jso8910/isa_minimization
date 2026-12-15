//! Reusable hardware proofs. A proof assumes only that fetched words belong
//! to its policy, so the edits it justifies stay safe for every subset.
use super::{Binding, ProofMethod, fields::Fields, netlist::Design, netlist::Edit, taint};
use crate::bdd::{Bdd, Id, Node};
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use std::{
    collections::{BTreeMap, HashMap},
    fs,
    path::{Path, PathBuf},
    sync::Arc,
    time::Instant,
};

/// A legality predicate that does not depend on one diagram's node numbers.
/// Entry `i` defines node `i + 2` as `[bit, low, high]`. Nodes 0 and 1 are
/// false and true.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SavedPolicy {
    root: u32,
    nodes: Vec<(u8, u32, u32)>,
}

impl SavedPolicy {
    pub fn save(bdd: &Bdd, root: Id) -> Self {
        fn visit(
            bdd: &Bdd,
            id: Id,
            ids: &mut HashMap<Id, u32>,
            nodes: &mut Vec<(u8, u32, u32)>,
        ) -> u32 {
            if let Some(&saved) = ids.get(&id) {
                return saved;
            }
            let Node(index, low, high) = bdd.nodes[id as usize];
            let low = visit(bdd, low, ids, nodes);
            let high = visit(bdd, high, ids, nodes);
            nodes.push((index - 1, low, high));
            let saved = nodes.len() as u32 + 1;
            ids.insert(id, saved);
            saved
        }
        let mut nodes = vec![];
        let root = visit(bdd, root, &mut HashMap::from([(0, 0), (1, 1)]), &mut nodes);
        Self { root, nodes }
    }

    /// Rebuild through Boolean operations. A hand-edited file can change the
    /// predicate, but it cannot create an invalid diagram.
    pub fn load(&self, bdd: &mut Bdd) -> Result<Id> {
        let mut ids: Vec<Id> = vec![0, 1];
        for &(bit, low, high) in &self.nodes {
            ensure!(bit < 32, "saved policy tests bit {bit}");
            let child = |index: u32| {
                ids.get(index as usize)
                    .copied()
                    .context("saved policy refers to a later node")
            };
            let (low, high) = (child(low)?, child(high)?);
            let set = bdd.bit(bit);
            let clear = bdd.not(set);
            let low = bdd.and(clear, low);
            let high = bdd.and(set, high);
            ids.push(bdd.or(low, high));
        }
        ids.get(self.root as usize)
            .copied()
            .context("saved policy has no root")
    }
}

/// A proof completed under a larger policy. Replay repeats that proof and
/// checks that the policy of the output directory is a subset.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SubsetProof {
    pub(super) method: ProofMethod,
    pub(super) legal: SavedPolicy,
}

impl SubsetProof {
    pub(super) fn certify(
        &self,
        design: &Design,
        binding: &Binding,
        edits: &[Edit],
        bdd: &Bdd,
        legal: Id,
        dir: &Path,
        end: Instant,
    ) -> Result<()> {
        ensure!(
            matches!(self.method, ProofMethod::Taint | ProofMethod::Miter),
            "only a sequential proof can be reused for a subset"
        );
        let mut scope = Bdd::new();
        let larger = self.legal.load(&mut scope)?;
        let smaller = SavedPolicy::save(bdd, legal).load(&mut scope)?;
        let excluded = scope.not(larger);
        ensure!(
            smaller != 0 && scope.and(smaller, excluded) == 0,
            "the policy is not a subset of the policy that the saved proof covers"
        );
        self.method
            .certify(design, binding, edits, &scope, larger, dir, end)?;
        decode_legality(design, binding, bdd, legal, dir, end)?;
        Ok(())
    }
}

pub(super) const DECODE: &str = "decode-legality";

/// The larger proof also shows that valid decode words obey the larger
/// policy. The smaller policy makes that particular check stronger, so prove
/// it again. An empty edit set leaves only this obligation. Nothing remains
/// if the binding already assumes legality at decode.
pub(super) fn decode_legality(
    design: &Design,
    binding: &Binding,
    bdd: &Bdd,
    legal: Id,
    dir: &Path,
    end: Instant,
) -> Result<bool> {
    if binding
        .handshake
        .as_ref()
        .is_some_and(|h| h.legal_at_decode)
    {
        return Ok(false);
    }
    taint::certify(design, binding, &[], bdd, legal, &dir.join(DECODE), end)
        .context("decode legality under the smaller policy")?;
    Ok(true)
}

impl ProofMethod {
    /// Files in a proof directory that document the completed proof.
    fn artifacts(&self) -> &'static [&'static str] {
        match self {
            Self::Taint => &["induction-model.json", "induction.sv", "proof.log"],
            Self::Miter => &["miter.json", "miter.sv", "proof.log"],
            Self::InputConstants => &["proof.log"],
            Self::Subset(proof) => proof.method.artifacts(),
        }
    }

    pub(super) fn copy_artifacts(&self, from: &Path, to: &Path) -> Result<()> {
        fs::create_dir_all(to)?;
        for artifact in self.artifacts() {
            let source = from.join(artifact);
            fs::copy(&source, to.join(artifact))
                .with_context(|| format!("copy proof artifact {}", source.display()))?;
        }
        Ok(())
    }
}

/// An edit set with a completed proof. Its area is measured.
pub(super) struct Certificate {
    pub excluded: Id,
    pub legal: Id,
    pub edits: Vec<Edit>,
    pub area: f64,
    /// Taint, miter or input constants. Subsets wrap it on use.
    pub method: ProofMethod,
    pub proof: PathBuf,
    /// Field ties that applied when these edits were chosen. The area already
    /// reflects their outcome, so they earn no further credit.
    pub ties: usize,
    pub traced: usize,
    pub precision: usize,
}

/// Certificates in order of increasing area.
#[derive(Default)]
pub(super) struct Registry(Vec<Certificate>);

impl Registry {
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// The smallest edit set that is proved for every word in `legal`.
    pub fn applicable(&self, bdd: &Bdd, legal: Id) -> Option<&Certificate> {
        self.0.iter().find(|c| !bdd.intersects(legal, c.excluded))
    }

    /// Whether a proof already covers these same edits under `legal`.
    pub fn covers(&self, bdd: &Bdd, legal: Id, edits: &[Edit]) -> bool {
        self.0
            .iter()
            .any(|c| c.edits == edits && !bdd.intersects(legal, c.excluded))
    }

    /// Keep a certificate unless another is at least as small and applies to
    /// at least the same policies. Drop the ones it supersedes.
    pub fn insert(&mut self, bdd: &Bdd, new: Certificate) -> bool {
        let dominates = |a: &Certificate, b: &Certificate| {
            a.area <= b.area && !bdd.intersects(b.legal, a.excluded)
        };
        if self.0.iter().any(|old| dominates(old, &new)) {
            return false;
        }
        self.0.retain(|old| !dominates(&new, old));
        let at = self.0.partition_point(|c| c.area <= new.area);
        self.0.insert(at, new);
        true
    }
}

/// The certified result of one emission. Pass it to `Model::register` to
/// offer the proof to later, stricter policies.
pub struct Certified {
    pub area: f64,
    pub edits: Vec<Edit>,
    /// Trace and precision ties in `edits`, including reused ones.
    pub traced: usize,
    pub precision: usize,
    pub method: ProofMethod,
    pub(super) legal: SavedPolicy,
    pub(super) dir: PathBuf,
    pub(super) ties: usize,
    /// New field ties and measured area reduction since the starting edits.
    pub(super) sample: (usize, f64),
    /// Edits only make sense for the model that proved them.
    pub(super) owner: Arc<()>,
}

/// Estimated area reduction from field ties that have not been tried yet.
/// This ranks search candidates and is never reported as a measurement.
pub(super) struct Credit {
    samples: BTreeMap<Id, (usize, f64)>,
    per_tie: f64,
    limit: f64,
}

impl Default for Credit {
    fn default() -> Self {
        Self {
            samples: BTreeMap::new(),
            per_tie: 0.75,
            limit: f64::INFINITY,
        }
    }
}

impl Credit {
    /// Fit `reduction = per_tie * ties` by least squares over the measured
    /// policies. Subtract one standard error, and never extrapolate past the
    /// largest reduction that was measured.
    pub fn record(&mut self, legal: Id, (ties, reduction): (usize, f64)) {
        if ties == 0 || !reduction.is_finite() {
            return;
        }
        self.samples.insert(legal, (ties, reduction.max(0.)));
        let points = || self.samples.values().map(|&(n, y)| (n as f64, y));
        let square: f64 = points().map(|(x, _)| x * x).sum();
        let slope = points().map(|(x, y)| x * y).sum::<f64>() / square;
        let error = if self.samples.len() > 1 {
            let residual: f64 = points().map(|(x, y)| (y - slope * x).powi(2)).sum();
            (residual / (self.samples.len() - 1) as f64 / square).sqrt()
        } else {
            0.
        };
        let limit = points().map(|(_, y)| y).fold(0., f64::max);
        self.per_tie = (slope - error).max(0.);
        self.limit = limit;
    }

    /// Each tie can remove part of a mux or data cone. The 5% cap applies to
    /// fitted credit too, until the actual edits are proved and mapped.
    pub fn reduction(&self, ties: usize, area: f64) -> f64 {
        (ties as f64 * self.per_tie)
            .min(self.limit)
            .min(area * 0.05)
    }
}

impl Fields {
    /// Ties that the policy permits beyond the `known` ones.
    pub(super) fn untried(&self, bdd: &Bdd, legal: Id, known: usize) -> usize {
        self.count(bdd, legal).saturating_sub(known)
    }
}

#[cfg(test)]
mod tests;
