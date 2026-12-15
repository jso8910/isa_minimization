//! Reduced ordered decision diagrams. Bit 31 comes first. 0 and 1 are terminals.
use std::collections::{HashMap, HashSet};
pub type Id = u32;
#[derive(Clone, Copy, Eq, Hash, PartialEq, Debug)]
pub struct Node(pub u8, pub Id, pub Id);
#[derive(Clone)]
pub struct Bdd {
    pub nodes: Vec<Node>,
    unique: HashMap<Node, Id>,
    cache: HashMap<(u8, Id, Id), Id>,
}
impl Bdd {
    pub fn new() -> Self {
        Self {
            nodes: vec![Node(0, 0, 0), Node(0, 1, 1)],
            unique: HashMap::new(),
            cache: HashMap::new(),
        }
    }
    pub fn bit(&mut self, i: u8) -> Id {
        self.make(i + 1, 0, 1)
    }
    fn make(&mut self, i: u8, l: Id, h: Id) -> Id {
        if l == h {
            return l;
        }
        let n = Node(i, l, h);
        *self.unique.entry(n).or_insert_with(|| {
            self.nodes.push(n);
            self.nodes.len() as Id - 1
        })
    }
    pub fn and(&mut self, a: Id, b: Id) -> Id {
        self.apply(0, a, b)
    }
    pub fn or(&mut self, a: Id, b: Id) -> Id {
        self.apply(1, a, b)
    }
    pub fn not(&mut self, a: Id) -> Id {
        self.apply(2, a, 1)
    }
    pub fn xor(&mut self, a: Id, b: Id) -> Id {
        self.apply(2, a, b)
    }
    fn apply(&mut self, op: u8, a: Id, b: Id) -> Id {
        let (a, b) = if a > b { (b, a) } else { (a, b) };
        if a == b {
            return if op == 2 { 0 } else { a };
        }
        if a == 0 {
            return if op == 0 { 0 } else { b };
        }
        if a == 1 && op != 2 {
            return if op == 0 { b } else { 1 };
        }
        let k = (op, a, b);
        if let Some(&r) = self.cache.get(&k) {
            return r;
        }
        let Node(i, x, y) = self.nodes[a as usize];
        let Node(j, z, w) = self.nodes[b as usize];
        let l = self.apply(op, if i < j { a } else { x }, if j < i { b } else { z });
        let h = self.apply(op, if i < j { a } else { y }, if j < i { b } else { w });
        let r = self.make(i.max(j), l, h);
        self.cache.insert(k, r);
        r
    }
    pub fn test(&self, mut n: Id, x: u32) -> bool {
        while n > 1 {
            let Node(i, l, h) = self.nodes[n as usize];
            n = if x >> (i - 1) & 1 == 1 { h } else { l };
        }
        n == 1
    }
    /// Return the bit only if every word in this nonempty set agrees.
    pub fn constant_bit(&self, root: Id, bit: u8) -> Option<bool> {
        if bit >= 32 {
            return None;
        }
        fn values(b: &Bdd, root: Id, bit: u8, cache: &mut HashMap<Id, u8>) -> u8 {
            if root == 0 {
                return 0;
            }
            if root == 1 {
                return 3;
            }
            if let Some(&result) = cache.get(&root) {
                return result;
            }
            let Node(index, lo, hi) = b.nodes[root as usize];
            let result = match index.cmp(&(bit + 1)) {
                std::cmp::Ordering::Less => 3,
                std::cmp::Ordering::Equal => u8::from(lo != 0) | (u8::from(hi != 0) << 1),
                std::cmp::Ordering::Greater => {
                    values(b, lo, bit, cache) | values(b, hi, bit, cache)
                }
            };
            cache.insert(root, result);
            result
        }
        match values(self, root, bit, &mut HashMap::new()) {
            1 => Some(false),
            2 => Some(true),
            _ => None,
        }
    }

    /// Count 32-bit words, accounting for bits skipped by reduction.
    pub fn count(&self, root: Id) -> u64 {
        fn visit(b: &Bdd, n: Id, width: u8, cache: &mut HashMap<Id, u64>) -> u64 {
            if n < 2 {
                return (n as u64) << width;
            }
            let Node(i, l, h) = b.nodes[n as usize];
            let subtotal = if let Some(&v) = cache.get(&n) {
                v
            } else {
                let v = visit(b, l, i - 1, cache) + visit(b, h, i - 1, cache);
                cache.insert(n, v);
                v
            };
            subtotal << (width - i)
        }
        visit(self, root, 32, &mut HashMap::new())
    }
    pub fn cube(&mut self, mask: u32, value: u32) -> Id {
        let mut r = 1;
        for bit in 0..32 {
            if mask >> bit & 1 != 0 {
                r = if value >> bit & 1 != 0 {
                    self.make(bit + 1, 0, r)
                } else {
                    self.make(bit + 1, r, 0)
                }
            }
        }
        r
    }
    /// True if every word in `a` is also in `b`.
    pub fn subset(&mut self, a: Id, b: Id) -> bool {
        self.and(a, b) == a
    }
    /// SAT of a conjunction without materializing another BDD. Disjoint
    /// pairs are remembered, so shared subgraphs cost one visit per pair
    /// instead of one per path. A satisfiable pair ends the whole query.
    pub fn intersects(&self, a: Id, b: Id) -> bool {
        fn visit(bdd: &Bdd, a: Id, b: Id, disjoint: &mut HashSet<(Id, Id)>) -> bool {
            if a == 0 || b == 0 {
                return false;
            }
            if a == 1 || b == 1 || a == b {
                return true;
            }
            let pair = (a.min(b), a.max(b));
            if disjoint.contains(&pair) {
                return false;
            }
            let Node(i, x, y) = bdd.nodes[a as usize];
            let Node(j, z, w) = bdd.nodes[b as usize];
            let found = visit(
                bdd,
                if i < j { a } else { x },
                if j < i { b } else { z },
                disjoint,
            ) || visit(
                bdd,
                if i < j { a } else { y },
                if j < i { b } else { w },
                disjoint,
            );
            if !found {
                disjoint.insert(pair);
            }
            found
        }
        visit(self, a, b, &mut HashSet::new())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn naive(bdd: &Bdd, a: Id, b: Id) -> bool {
        if a == 0 || b == 0 {
            return false;
        }
        if a == 1 || b == 1 || a == b {
            return true;
        }
        let Node(i, x, y) = bdd.nodes[a as usize];
        let Node(j, z, w) = bdd.nodes[b as usize];
        naive(bdd, if i < j { a } else { x }, if j < i { b } else { z })
            || naive(bdd, if i < j { a } else { y }, if j < i { b } else { w })
    }

    #[test]
    fn memoized_intersection_matches_naive_and_materialized() {
        let mut bdd = Bdd::new();
        let mut state = 0x9e37_79b9_7f4a_7c15_u64;
        let mut random = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            (state >> 16) as u32
        };
        // Sparse cube unions over ten bits yield both overlapping and disjoint pairs.
        let mut roots = vec![0, 1];
        for _ in 0..40 {
            let mut root = 0;
            for _ in 0..=random() % 4 {
                let mask = (random() | random()) & 0x3ff;
                let value = random() & mask;
                let cube = bdd.cube(mask, value);
                root = bdd.or(root, cube);
            }
            roots.push(root);
        }
        let (mut hits, mut misses) = (0, 0);
        for &a in &roots {
            for &b in &roots {
                let expected = naive(&bdd, a, b);
                assert_eq!(bdd.intersects(a, b), expected);
                assert_eq!(bdd.and(a, b) != 0, expected);
                if expected { hits += 1 } else { misses += 1 }
            }
        }
        assert!(hits > 100 && misses > 100);
    }

    #[test]
    fn intersection_of_dense_disjoint_sets_is_not_path_bound() {
        // Odd and even parity share every prefix, giving 2^32 paths but 32 levels.
        let mut bdd = Bdd::new();
        let mut odd = 0;
        for bit in 0..32 {
            let x = bdd.bit(bit);
            odd = bdd.xor(odd, x);
        }
        let even = bdd.not(odd);
        assert!(!bdd.intersects(odd, even));
        assert!(bdd.subset(odd, 1) && !bdd.subset(odd, even));
    }
}
