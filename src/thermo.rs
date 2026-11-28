//! Continuous-time reversible Figure 7 and whole-soup port graph dynamics.
use crate::inet::{Bath, CellKind, Package, Port};
use crate::mll::{Formula, ProofNet, fontana_figure7_fixtures, react_fontana_fig7};
use std::collections::{BTreeMap, HashMap};
use std::time::Instant;

/// SplitMix64, with open-interval uniforms for exponential holding times.
pub struct Random(u64);
impl Random {
    pub fn new(seed: u64) -> Self {
        Self(seed)
    }
    fn word(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }
    fn unit(&mut self) -> f64 {
        ((self.word() >> 12) as f64 + 0.5) / ((1u64 << 52) as f64)
    }
    fn index(&mut self, n: usize) -> usize {
        assert!(n > 0);
        let n = n as u64;
        loop {
            let x = self.word() as u128 * n as u128;
            if x as u64 >= n.wrapping_neg() % n {
                return (x >> 64) as usize;
            }
        }
    }
}

#[derive(Clone)]
struct Molecule {
    roots: Vec<usize>,
    net: ProofNet,
}

/// Conclusion occurrences carry persistent labels. A microscopic vessel state is
/// completely specified by the axiom involution on their leaves.
pub struct FigureVessel {
    formulas: Vec<Formula>,
    offsets: Vec<usize>,
    owner: Vec<usize>,
    literals: Vec<(u16, bool)>,
    pub initial: Vec<usize>,
}

impl FigureVessel {
    pub fn new(nets: &[ProofNet]) -> Result<Self, crate::mll::DrError> {
        let mut v = Self {
            formulas: vec![],
            offsets: vec![],
            owner: vec![],
            literals: vec![],
            initial: vec![],
        };
        for net in nets {
            net.verify_danos_regnier(false)?;
            let base = v.initial.len();
            v.initial.extend(net.partner.iter().map(|p| base + p));
            for f in &net.conclusions {
                v.offsets.push(v.literals.len());
                v.owner
                    .extend(std::iter::repeat_n(v.formulas.len(), f.leaves()));
                f.collect_leaves(&mut v.literals);
                v.formulas.push(f.clone());
            }
        }
        Ok(v)
    }
    fn molecules(&self, state: &[usize]) -> Vec<Molecule> {
        let mut seen = vec![false; self.formulas.len()];
        let mut remap = vec![0; state.len()];
        let mut out = Vec::new();
        for start in 0..seen.len() {
            if seen[start] {
                continue;
            }
            let mut roots = vec![start];
            seen[start] = true;
            let mut i = 0;
            while i < roots.len() {
                let r = roots[i];
                i += 1;
                for &mate in &state[self.offsets[r]..self.offsets[r] + self.formulas[r].leaves()] {
                    let q = self.owner[mate];
                    if !seen[q] {
                        seen[q] = true;
                        roots.push(q);
                    }
                }
            }
            roots.sort_unstable();
            let leaves: Vec<_> = roots
                .iter()
                .flat_map(|&r| self.offsets[r]..self.offsets[r] + self.formulas[r].leaves())
                .collect();
            for (i, &p) in leaves.iter().enumerate() {
                remap[p] = i;
            }
            let net = ProofNet {
                conclusions: roots.iter().map(|&r| self.formulas[r].clone()).collect(),
                partner: leaves.iter().map(|&p| remap[state[p]]).collect(),
            };
            out.push(Molecule { roots, net });
        }
        out
    }
    fn splice(
        &self,
        state: &[usize],
        a: &Molecule,
        i: usize,
        b: &Molecule,
        j: usize,
    ) -> Option<Vec<usize>> {
        let products = react_fontana_fig7(&a.net, i, &b.net, j)?;
        if products.len() != 2
            || products
                .iter()
                .any(|p| p.verify_danos_regnier(false).is_err())
        {
            return None;
        }
        let cut = [a.roots[i], b.roots[j]];
        let surviving: Vec<_> = a
            .roots
            .iter()
            .chain(&b.roots)
            .copied()
            .filter(|r| !cut.contains(r))
            .collect();
        let mut next = state.to_vec();
        // extract_molecules retains the surviving conclusion order of the single
        // connected primary product. Lift both returned matchings to global IDs.
        for (net, roots) in products.iter().zip([surviving.as_slice(), &cut]) {
            let leaves: Vec<_> = roots
                .iter()
                .flat_map(|&r| self.offsets[r]..self.offsets[r] + self.formulas[r].leaves())
                .collect();
            for (k, &q) in net.partner.iter().enumerate() {
                next[leaves[k]] = leaves[q];
            }
        }
        Some(next)
    }

    /// Undo the leaf splices in reverse order. An earlier insertion may cut a wire
    /// incident to an already inserted leaf, exactly recovering internal axiom links.
    fn unsplice(
        &self,
        state: &mut [usize],
        cut: [usize; 2],
        edges: &mut Vec<(usize, usize)>,
        remaining: usize,
        target: &[usize],
        out: &mut Vec<Vec<usize>>,
    ) {
        if remaining == 0 {
            let mols = self.molecules(state);
            let locate = |r| {
                mols.iter()
                    .find_map(|m| m.roots.binary_search(&r).ok().map(|i| (m, i)))
                    .unwrap()
            };
            let ((a, i), (b, j)) = (locate(cut[0]), locate(cut[1]));
            if a.roots != b.roots
                && a.net.verify_danos_regnier(false).is_ok()
                && b.net.verify_danos_regnier(false).is_ok()
                && self.splice(state, a, i, b, j).as_deref() == Some(target)
            {
                out.push(state.to_vec());
            }
            return;
        }
        let k = remaining - 1;
        let (p, q) = (self.offsets[cut[0]] + k, self.offsets[cut[1]] + k);
        for s in 0..edges.len() {
            let orig = edges[s];
            let (mut x, mut y) = orig;
            if self.literals[x].0 != self.literals[p].0 {
                continue;
            }
            if self.literals[x] == self.literals[p] {
                std::mem::swap(&mut x, &mut y);
            }
            state[x] = p;
            state[p] = x;
            state[y] = q;
            state[q] = y;
            edges[s] = (x, p);
            edges.push((y, q));
            self.unsplice(state, cut, edges, k, target, out);
            edges.pop();
            edges[s] = orig;
            state[x] = y;
            state[y] = x;
            state[p] = q;
            state[q] = p;
        }
    }
    fn neighbors(&self, state: &[usize]) -> Vec<(Vec<usize>, bool)> {
        let mols = self.molecules(state);
        let mut out = Vec::new();
        for (ai, a) in mols.iter().enumerate() {
            for b in &mols[ai + 1..] {
                for i in 0..a.roots.len() {
                    for j in 0..b.roots.len() {
                        if let Some(next) = self.splice(state, a, i, b, j)
                            && next != state
                        {
                            out.push((next, true));
                        }
                    }
                }
                for (w, p) in [(a, b), (b, a)] {
                    if !w.net.is_eta_identity() {
                        continue;
                    }
                    let mut edges = Vec::new();
                    for &r in &p.roots {
                        for x in self.offsets[r]..self.offsets[r] + self.formulas[r].leaves() {
                            if x < state[x] {
                                edges.push((x, state[x]));
                            }
                        }
                    }
                    let mut precursors = Vec::new();
                    self.unsplice(
                        &mut state.to_vec(),
                        [w.roots[0], w.roots[1]],
                        &mut edges,
                        self.formulas[w.roots[0]].leaves(),
                        state,
                        &mut precursors,
                    );
                    out.extend(precursors.into_iter().map(|s| (s, false)));
                }
            }
        }
        out
    }

    /// Enumerate the reachable finite labeled class once, including parallel
    /// site channels. For small vessels this also gives the exact partition sum.
    pub fn compile(&self) -> FigureNetwork {
        let mut ids = HashMap::from([(self.initial.clone(), 0)]);
        let mut states = vec![self.initial.clone()];
        let mut water = Vec::new();
        let mut adjacency = Vec::new();
        let mut i = 0;
        while i < states.len() {
            water.push(
                self.molecules(&states[i])
                    .iter()
                    .filter(|m| m.net.is_eta_identity())
                    .count(),
            );
            let mut counts = BTreeMap::new();
            for (s, forward) in self.neighbors(&states[i]) {
                let id = *ids.entry(s.clone()).or_insert_with(|| {
                    states.push(s);
                    states.len() - 1
                });
                *counts.entry((id, forward)).or_insert(0usize) += 1;
            }
            adjacency.push(counts);
            i += 1;
        }
        FigureNetwork { adjacency, water }
    }
}

pub struct FigureNetwork {
    adjacency: Vec<BTreeMap<(usize, bool), usize>>,
    water: Vec<usize>,
}

impl FigureNetwork {
    pub fn water_counts(&self) -> &[usize] {
        &self.water
    }
    /// Fuel exchanges one product pair for the matched precursor pair. It has
    /// its own reverse and consumes work mu/T per water removed.
    fn clocks(&self, equilibrium: f64, pump: Option<f64>) -> Vec<Vec<(usize, f64, bool, i32)>> {
        assert!(equilibrium.is_finite() && equilibrium > 0.0);
        self.adjacency
            .iter()
            .enumerate()
            .map(|(i, edges)| {
                let mut clocks = Vec::new();
                for (&(j, _), &count) in edges {
                    let dw = self.water[j] as i32 - self.water[i] as i32;
                    let k = count as f64 * equilibrium.powf(dw as f64 / 2.0);
                    clocks.push((j, k, false, dw));
                    if let Some(mu) = pump
                        && dw != 0
                    {
                        clocks.push((j, k * (-mu * dw as f64 / 2.0).exp(), true, dw));
                    }
                }
                clocks
            })
            .collect()
    }
    pub fn gibbs(&self, equilibrium: f64) -> Vec<f64> {
        let weights: Vec<_> = self
            .water
            .iter()
            .map(|&w| equilibrium.powi(w as i32))
            .collect();
        let z: f64 = weights.iter().sum();
        weights.iter().map(|w| w / z).collect()
    }
}

#[derive(Debug)]
pub struct FigureSample {
    pub occupation: Vec<f64>,
    pub time: f64,
    /// Esterification and water-removal exchange, each [water increases, decreases].
    pub flux_counts: [[u64; 2]; 2],
    /// Event counts keyed by `(is_pump_exchange, |dw|)` -> `[dw > 0, dw < 0]`,
    /// exact for networks containing `|dw| = 2` or mixed water-step channels.
    pub event_counts_by_step: BTreeMap<(bool, usize), [u64; 2]>,
    pub crossings: BTreeMap<(usize, usize), u64>,
}

impl FigureNetwork {
    pub fn sample(
        &self,
        equilibrium: f64,
        pump: Option<f64>,
        events: usize,
        rng: &mut Random,
    ) -> FigureSample {
        let clocks = self.clocks(equilibrium, pump);
        let total: Vec<f64> = clocks
            .iter()
            .map(|row| row.iter().map(|e| e.1).sum())
            .collect();
        let mut sample = FigureSample {
            occupation: vec![0.0; clocks.len()],
            time: 0.0,
            flux_counts: [[0; 2]; 2],
            event_counts_by_step: BTreeMap::new(),
            crossings: BTreeMap::new(),
        };
        let mut i = 0;
        let burn = events / 5;
        for s in 0..burn + events {
            if total[i] == 0.0 {
                sample.occupation[i] = 1.0;
                return sample;
            }
            let dt = -rng.unit().ln() / total[i];
            let mut pos = rng.unit() * total[i];
            let &(j, _, exchange, dw) = clocks[i]
                .iter()
                .find(|e| {
                    pos -= e.1;
                    pos <= 0.0
                })
                .unwrap_or(clocks[i].last().unwrap());
            if s >= burn {
                sample.time += dt;
                sample.occupation[i] += dt;
                *sample.crossings.entry((i, j)).or_default() += 1;
                let step = dw.unsigned_abs() as usize;
                sample.flux_counts[exchange as usize][(dw < 0) as usize] += step as u64;
                if step > 0 {
                    sample
                        .event_counts_by_step
                        .entry((exchange, step))
                        .or_default()[(dw < 0) as usize] += 1;
                }
            }
            i = j;
        }
        for p in &mut sample.occupation {
            *p /= sample.time;
        }
        sample
    }
}

#[cfg(test)]
mod proof_tests {
    use super::*;
    fn check_reverses(v: &FigureVessel) -> FigureNetwork {
        let g = v.compile();
        for (i, row) in g.adjacency.iter().enumerate() {
            for (&(j, f), n) in row {
                assert_eq!(
                    g.adjacency[j].get(&(i, !f)),
                    Some(n),
                    "microscopic witness count"
                );
            }
        }
        g
    }
    #[test]
    fn figure7_labeled_class_is_reversible() {
        let (a, b, ..) = fontana_figure7_fixtures();
        let v = FigureVessel::new(&[a.clone(), b.clone(), a, b]).unwrap();
        let g = check_reverses(&v);
        assert!(g.water.len() > 3 && g.water.contains(&2));
        let p = g.gibbs(4.0);
        let q = g.clocks(4.0, None);
        for (i, row) in q.iter().enumerate() {
            for &(j, _, _, _) in row {
                let rate =
                    |a: usize, b: usize| q[a].iter().filter(|e| e.0 == b).map(|e| e.1).sum::<f64>();
                assert_eq!(p[i] * rate(i, j), p[j] * rate(j, i));
            }
        }
    }
    #[test]
    fn internal_links_and_two_water_product() {
        let f = Formula::par(Formula::pos(0), Formula::neg(0));
        let a = ProofNet {
            conclusions: vec![f.clone()],
            partner: vec![1, 0],
        };
        let b = ProofNet {
            conclusions: vec![f.dual(), Formula::pos(0), Formula::neg(0)],
            partner: vec![2, 3, 0, 1],
        };
        let v = FigureVessel::new(&[a, b]).unwrap();
        let g = check_reverses(&v);
        assert!(g.water.contains(&2));
    }
}

const KINDS: [CellKind; 4] = [CellKind::Con0, CellKind::Con1, CellKind::Dup, CellKind::Era];
fn port(id: u32, s: u8) -> Port {
    Port::new(id, s)
}

/// Swap-delete gives a uniform draw in constant time. Indices carry no physical label.
#[derive(Default, Clone)]
struct Bag {
    ids: Vec<u32>,
    at: HashMap<u32, usize>,
}
impl Bag {
    fn insert(&mut self, id: u32) {
        if let std::collections::hash_map::Entry::Vacant(e) = self.at.entry(id) {
            e.insert(self.ids.len());
            self.ids.push(id);
        }
    }
    fn remove(&mut self, id: u32) {
        if let Some(i) = self.at.remove(&id) {
            self.ids.swap_remove(i);
            if i < self.ids.len() {
                *self.at.get_mut(&self.ids[i]).unwrap() = i;
            }
        }
    }
    fn n(&self) -> f64 {
        self.ids.len() as f64
    }
    fn one(&self, pick: &mut impl FnMut(usize) -> usize) -> u32 {
        self.ids[pick(self.ids.len())]
    }
    fn pair(&self, pick: &mut impl FnMut(usize) -> usize) -> [u32; 2] {
        let i = pick(self.ids.len());
        let j = pick(self.ids.len() - 1);
        [self.ids[i], self.ids[j + usize::from(j >= i)]]
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SoupRule {
    Join(usize, bool),
    Split(usize, bool),
    Anni(usize),
    Coanni(usize, usize),
    Eras(usize),
    Coeras(usize),
    Void,
    Covoid,
    Comm(usize, usize),
    Uncomm(usize, usize),
}
use SoupRule::*;

#[derive(Clone, Copy)]
pub struct SoupConditions {
    /// Standard volume in units of a single binding volume.
    pub volume: f64,
    /// Free energy per incorporated skeleton cell, in units of T.
    pub binding: f64,
    /// Log activated/ground activity ratio of an ideal fast-exchange reservoir.
    /// None supplies only ground monomers and removes the activated channel.
    pub fuel: Option<f64>,
    pub reversible: bool,
}
impl SoupConditions {
    fn ground_fraction(self, kind: usize) -> f64 {
        if kind == 0
            && let Some(mu) = self.fuel
        {
            1.0 / (1.0 + mu.exp())
        } else {
            1.0
        }
    }
    pub fn closed(volume: f64) -> Self {
        Self {
            volume,
            binding: 0.0,
            fuel: None,
            reversible: true,
        }
    }
}

#[derive(Default)]
struct Patch {
    cut: Vec<Port>,
    links: Vec<(Port, Port)>,
    consume: Vec<(u32, usize)>,
    refund: Vec<(u32, usize)>,
    drop_cap: Option<u32>,
}

/// Fixed, distinguishable skeletons have stable u32 IDs even while dissolved.
/// Boundary caps represent anonymous open ends. A cap-cap edge is a bare open
/// wire. Empty scalar loops have weight one, including in inverse embeddings.
#[derive(Clone)]
pub struct WholeSoupNet {
    mass: usize,
    kinds: Vec<CellKind>,
    ports: Vec<[Port; 3]>,
    bath: [Bag; 4],
    caps: Bag,
    unused_caps: Vec<u32>,
    erasers: Bag,
    wires: Bag,
    // Separate indices allow one cell simultaneously to be in a cut and a square.
    motifs: [Bag; 36],
}

impl WholeSoupNet {
    pub fn new(inventory: Bath) -> Self {
        assert!(inventory.total_cells() < 1 << 30);
        let mass = inventory.total_cells() as usize;
        let mut net = Self {
            mass,
            kinds: vec![CellKind::Free; mass],
            ports: vec![[Port::NONE; 3]; mass],
            bath: Default::default(),
            caps: Bag::default(),
            unused_caps: vec![],
            erasers: Bag::default(),
            wires: Bag::default(),
            motifs: std::array::from_fn(|_| Bag::default()),
        };
        let mut id = 0;
        for (k, &n) in inventory.0.iter().enumerate() {
            for _ in 0..n {
                net.bath[k].insert(id);
                id += 1;
            }
        }
        net
    }
    /// Unincorporated skeleton inventory, summed over their chemostatted charge states.
    pub fn bath_counts(&self) -> Bath {
        Bath(std::array::from_fn(|k| self.bath[k].ids.len() as u64))
    }
    /// Resolve a graph port, including boundary caps and bare wires.
    pub fn neighbor(&self, p: Port) -> Option<Port> {
        let q = *self.ports.get(p.node())?.get(p.slot())?;
        (q != Port::NONE).then_some(q)
    }
    pub fn live_cells(&self) -> usize {
        self.mass - self.bath.iter().map(|b| b.ids.len()).sum::<usize>()
    }
    pub fn free_ports(&self) -> usize {
        self.caps.ids.len()
    }
    fn cap(&mut self) -> u32 {
        let id = self.unused_caps.pop().unwrap_or_else(|| {
            let id = self.ports.len();
            assert!(id < 1 << 30, "port arena exhausted");
            self.ports.push([Port::NONE; 3]);
            self.kinds.push(CellKind::Free);
            id as u32
        });
        self.kinds[id as usize] = CellKind::RootCap;
        self.caps.insert(id);
        id
    }
    fn take(&mut self, id: u32, k: usize) {
        debug_assert!(self.bath[k].at.contains_key(&id));
        self.bath[k].remove(id);
        self.kinds[id as usize] = KINDS[k];
        if k == 3 {
            self.erasers.insert(id);
        }
    }
    fn give(&mut self, id: u32, k: usize) {
        self.kinds[id as usize] = CellKind::Free;
        if k == 3 {
            self.erasers.remove(id);
        }
        self.bath[k].insert(id);
    }
    fn opp(&self, p: Port) -> Port {
        self.ports[p.node()][p.slot()]
    }
    fn wire(&mut self, p: Port, q: Port) {
        debug_assert!(p != q && self.opp(p) == Port::NONE && self.opp(q) == Port::NONE);
        self.ports[p.node()][p.slot()] = q;
        self.ports[q.node()][q.slot()] = p;
        self.wires.insert(p.min(q).0);
    }
    fn unwire(&mut self, p: Port) {
        let q = self.opp(p);
        if q != Port::NONE {
            self.wires.remove(p.min(q).0);
            self.ports[p.node()][p.slot()] = Port::NONE;
            self.ports[q.node()][q.slot()] = Port::NONE;
        }
    }
    /// Import a connected or disconnected full matching. External endpoints are
    /// explicitly numbered here, so both ends of a bare wire can be imported.
    pub fn seed(&mut self, kinds: &[CellKind], ends: usize, links: &[(Port, Port)]) -> Vec<u32> {
        let mut ids = Vec::with_capacity(kinds.len() + ends);
        let mut used = vec![[false; 3]; kinds.len() + ends];
        let mut need = [0; 4];
        for &k in kinds {
            need[k.bath_idx().expect("seed requires combinators")] += 1;
        }
        for (b, n) in self.bath.iter().zip(need) {
            assert!(b.ids.len() >= n);
        }
        for &(p, q) in links {
            for e in [p, q] {
                let n = kinds
                    .get(e.node())
                    .unwrap_or(&CellKind::RootCap)
                    .port_count();
                assert!(
                    e.slot() < n && !used[e.node()][e.slot()],
                    "invalid seed wire"
                );
                used[e.node()][e.slot()] = true;
            }
        }
        for (i, u) in used.iter().enumerate() {
            assert!(
                u[..kinds.get(i).unwrap_or(&CellKind::RootCap).port_count()]
                    .iter()
                    .all(|x| *x)
            );
        }
        for &k in kinds {
            let k = k.bath_idx().unwrap();
            let id = *self.bath[k].ids.last().unwrap();
            self.take(id, k);
            ids.push(id);
        }
        ids.extend((0..ends).map(|_| self.cap()));
        let map = |p: Port| port(ids[p.node()], p.slot() as u8);
        for &(p, q) in links {
            self.wire(map(p), map(q));
        }
        for &id in &ids[..kinds.len()] {
            self.index_motifs(id, true);
        }
        ids.truncate(kinds.len());
        ids
    }
    pub fn seed_package(&mut self, pkg: &Package) -> Vec<u32> {
        let mut wires = Vec::new();
        for (i, k) in pkg.kinds.iter().enumerate() {
            for s in 0..k.port_count() {
                let p = port(i as u32, s as u8);
                let q = pkg.ports[i][s];
                if p < q {
                    wires.push((p, q));
                }
            }
        }
        self.seed(&pkg.kinds, 1, &wires)
    }
    fn kind(&self, id: u32) -> Option<usize> {
        self.kinds[id as usize].bath_idx()
    }
    fn square(&self, a: u32) -> Option<[u32; 4]> {
        let j = self.kind(a)?;
        if j == 3 {
            return None;
        }
        let [_, x, y] = self.ports[a as usize];
        if x.slot() != 1 || y.slot() != 1 || x == y {
            return None;
        }
        let (b, d) = (x.node_u32(), y.node_u32());
        let k = self.kind(b)?;
        if j >= k || k == 3 || self.kind(d) != Some(k) {
            return None;
        }
        let z = self.opp(port(b, 2));
        let c = z.node_u32();
        if z.slot() == 1 && c != a && self.kind(c) == Some(j) && self.opp(port(c, 2)) == port(d, 2)
        {
            Some([a, c, b, d])
        } else {
            None
        }
    }
    fn index_motifs(&mut self, id: u32, insert: bool) {
        let Some(k) = self.kind(id) else { return };
        let p = self.opp(port(id, 0));
        let mut keys = [None; 3];
        if p.is_principal()
            && let Some(l) = self.kind(p.node_u32())
            && (k < l || (k == l && id < p.node_u32()))
        {
            keys[0] = Some(4 * k + l);
        }
        if k < 2 {
            let root = self.opp(port(id, if k == 0 { 2 } else { 0 }));
            if self.kinds[root.node()] == CellKind::RootCap {
                keys[1] = Some(16 + k);
            }
        }
        if let Some([_, _, b, _]) = self.square(id) {
            keys[2] = Some(20 + 4 * k + self.kind(b).unwrap());
        }
        for key in keys.into_iter().flatten() {
            if insert {
                self.motifs[key].insert(id);
            } else {
                self.motifs[key].remove(id);
            }
        }
    }
    // Appending all distance-two neighbors covers each possible square anchor.
    fn neighborhood(&self, seeds: &[u32]) -> Vec<u32> {
        let mut ids = seeds.to_vec();
        for _ in 0..2 {
            let n = ids.len();
            for i in 0..n {
                let id = ids[i];
                let kind = self.kinds[id as usize];
                for &p in &self.ports[id as usize][..kind.port_count()] {
                    if p != Port::NONE {
                        ids.push(p.node_u32());
                    }
                }
            }
            ids.sort_unstable();
            ids.dedup();
        }
        ids
    }
    fn apply(&mut self, patch: Patch) {
        let mut ids = Vec::new();
        for &p in &patch.cut {
            ids.extend([p.node_u32(), self.opp(p).node_u32()]);
        }
        for &(p, q) in &patch.links {
            ids.extend([p.node_u32(), q.node_u32()]);
        }
        ids.sort_unstable();
        ids.dedup();
        let affected = self.neighborhood(&ids);
        for &id in &affected {
            self.index_motifs(id, false);
        }
        for p in patch.cut {
            self.unwire(p);
        }
        for (id, k) in patch.refund {
            self.give(id, k);
        }
        for (id, k) in patch.consume {
            self.take(id, k);
        }
        if let Some(id) = patch.drop_cap {
            self.caps.remove(id);
            self.kinds[id as usize] = CellKind::Free;
            self.unused_caps.push(id);
        }
        for (p, q) in patch.links {
            self.wire(p, q);
        }
        // Unchanged anchors in the old neighborhood must also be indexed again.
        // Edges outside the edited endpoints are unchanged, so their distance
        // to the union of endpoints is unchanged.
        for id in affected {
            self.index_motifs(id, true);
        }
    }
    /// Relocate an interface. Both ends may be moved, including two slots of
    /// the same cell. Each internal interface wire is emitted exactly once.
    fn transfer(&self, patch: &mut Patch, old: &[Port], new: &[Port]) {
        for (i, &p) in old.iter().enumerate() {
            let q = self.opp(p);
            patch.cut.push(p);
            match old.iter().position(|&x| x == q) {
                Some(j) if i < j => patch.links.push((new[i], new[j])),
                Some(_) => (),
                None => patch.links.push((new[i], q)),
            }
        }
    }
    fn clocks(&self, cfg: SoupConditions, out: &mut Vec<(SoupRule, f64)>) {
        out.clear();
        let v = cfg.volume;
        let b = |k: usize| self.bath[k].n();
        let m = |k: usize| self.motifs[k].n();
        let (f, w, e) = (self.caps.n(), self.wires.n(), self.erasers.n());
        // Standard energies derive from a single state function, as do all
        // powers of volume. Changing a rule independently may drive a cycle.
        let mut add = |r, n: f64, delta: i32, enabled| {
            if enabled && n > 0.0 {
                let rate = n * (-0.5 * cfg.binding * delta as f64).exp();
                assert!(rate.is_finite() && rate > 0.0);
                out.push((r, rate));
            }
        };
        for k in 0..2 {
            for star in [false, true] {
                if star && (k != 0 || cfg.fuel.is_none()) {
                    continue;
                }
                let fraction = if star {
                    1.0 / (1.0 + (-cfg.fuel.unwrap()).exp())
                } else {
                    cfg.ground_fraction(k)
                };
                add(
                    Join(k, star),
                    f * (f - 1.0) * b(k) * fraction / v.powi(2),
                    1,
                    k == 0 || cfg.reversible,
                );
                add(Split(k, star), m(16 + k), -1, k == 1 || cfg.reversible);
            }
        }
        for j in 0..3 {
            add(Anni(j), m(4 * j + j), -2, true);
            let bath_pairs = b(j) * (b(j) - 1.0) * cfg.ground_fraction(j).powi(2) / 2.0;
            for (sites, count) in [3.0, 12.0 * w, 4.0 * w * (w - 1.0)].into_iter().enumerate() {
                add(
                    Coanni(j, sites),
                    bath_pairs * count / v.powi(3),
                    2,
                    cfg.reversible,
                );
            }
            add(Eras(j), m(4 * j + 3) * b(3) / v, 0, true);
            add(
                Coeras(j),
                e * (e - 1.0) * b(j) * cfg.ground_fraction(j) / v.powi(2),
                0,
                cfg.reversible,
            );
            for k in j + 1..3 {
                add(
                    Comm(j, k),
                    m(4 * j + k) * b(j) * b(k) * cfg.ground_fraction(j) / v.powi(3),
                    2,
                    true,
                );
                add(Uncomm(j, k), m(20 + 4 * j + k), -2, cfg.reversible);
            }
        }
        add(Void, m(15), -2, true);
        add(Covoid, b(3) * (b(3) - 1.0) / (2.0 * v), 2, cfg.reversible);
    }
    fn fire(&mut self, r: SoupRule, pick: &mut impl FnMut(usize) -> usize) {
        let mut patch = Patch::default();
        let cut_pair = |j: usize, k: usize| &self.motifs[4 * j + k];
        let aux = |a, b| [port(a, 1), port(b, 1), port(a, 2), port(b, 2)];
        let principals = |x: [u32; 4]| x.map(|id| port(id, 0));
        let square_edges = |[a, c, b, d]: [u32; 4]| {
            [
                (port(a, 1), port(b, 1)),
                (port(a, 2), port(d, 1)),
                (port(c, 1), port(b, 2)),
                (port(c, 2), port(d, 2)),
            ]
        };
        match r {
            Join(k, _) => {
                let id = self.bath[k].one(pick);
                let [c, d] = self.caps.pair(pick);
                let (root, l, h) = if k == 0 { (2, 0, 1) } else { (0, 1, 2) };
                self.transfer(
                    &mut patch,
                    &[port(c, 0), port(d, 0)],
                    &[port(id, l), port(id, h)],
                );
                patch.links.push((port(id, root), port(c, 0)));
                patch.consume.push((id, k));
                patch.drop_cap = Some(d);
            }
            Split(k, _) => {
                let id = self.motifs[16 + k].one(pick);
                let (root, l, h) = if k == 0 { (2, 0, 1) } else { (0, 1, 2) };
                let c = self.opp(port(id, root));
                let d = self.cap();
                self.transfer(&mut patch, &[port(id, l), port(id, h)], &[c, port(d, 0)]);
                patch.cut.push(port(id, root));
                patch.refund.push((id, k));
            }
            Anni(k) => {
                let a = cut_pair(k, k).one(pick);
                let b = self.opp(port(a, 0)).node_u32();
                let sockets = aux(a, b);
                for (i, &p) in sockets.iter().enumerate() {
                    patch.cut.push(p);
                    let x = self.opp(p);
                    if sockets.contains(&x) {
                        continue;
                    }
                    let mut j = i ^ 1;
                    while let Some(t) = sockets.iter().position(|&s| s == self.opp(sockets[j])) {
                        j = t ^ 1;
                    }
                    if i < j {
                        patch.links.push((x, self.opp(sockets[j])));
                    }
                }
                patch.cut.push(port(a, 0));
                patch.refund.extend([(a, k), (b, k)]);
            }
            Coanni(k, sites) => {
                let mut cells = self.bath[k].pair(pick);
                cells.sort_unstable();
                let [a, b] = cells;
                let s = aux(a, b);
                patch.consume.extend([(a, k), (b, k)]);
                patch.links.push((port(a, 0), port(b, 0)));
                let oriented = |wire: u32, flip| {
                    let p = Port(wire);
                    let q = self.opp(p);
                    if flip { (q, p) } else { (p, q) }
                };
                match sites {
                    2 => {
                        let wires = self.wires.pair(pick);
                        for (i, w) in wires.into_iter().enumerate() {
                            let (x, y) = oriented(w, pick(2) != 0);
                            patch.cut.push(x);
                            patch.links.extend([(s[2 * i], x), (s[2 * i + 1], y)]);
                        }
                    }
                    1 => {
                        const PAIRS: [(usize, usize); 6] =
                            [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];
                        let (i, j) = PAIRS[pick(6)];
                        let mut rest = (0..4).filter(|&l| l != i && l != j);
                        let (x, y) = oriented(self.wires.one(pick), pick(2) != 0);
                        patch.cut.push(x);
                        patch.links.extend([
                            (s[i], s[j]),
                            (s[rest.next().unwrap()], x),
                            (s[rest.next().unwrap()], y),
                        ]);
                    }
                    0 => {
                        let j = 1 + pick(3);
                        let mut rest = (1..4).filter(|&l| l != j);
                        patch.links.extend([
                            (s[0], s[j]),
                            (s[rest.next().unwrap()], s[rest.next().unwrap()]),
                        ]);
                    }
                    _ => unreachable!(),
                }
            }
            Void | Covoid => {
                if r == Void {
                    let a = cut_pair(3, 3).one(pick);
                    let b = self.opp(port(a, 0)).node_u32();
                    patch.cut.push(port(a, 0));
                    patch.refund.extend([(a, 3), (b, 3)]);
                } else {
                    let [a, b] = self.bath[3].pair(pick);
                    patch.links.push((port(a, 0), port(b, 0)));
                    patch.consume.extend([(a, 3), (b, 3)]);
                }
            }
            Eras(k) | Coeras(k) => {
                if matches!(r, Eras(_)) {
                    let a = cut_pair(k, 3).one(pick);
                    let e = self.opp(port(a, 0)).node_u32();
                    let d = self.bath[3].one(pick);
                    self.transfer(
                        &mut patch,
                        &[port(a, 1), port(a, 2)],
                        &[port(e, 0), port(d, 0)],
                    );
                    patch.cut.push(port(a, 0));
                    patch.consume.push((d, 3));
                    patch.refund.push((a, k));
                } else {
                    let [e, d] = self.erasers.pair(pick);
                    let a = self.bath[k].one(pick);
                    self.transfer(
                        &mut patch,
                        &[port(e, 0), port(d, 0)],
                        &[port(a, 1), port(a, 2)],
                    );
                    patch.links.push((port(a, 0), port(e, 0)));
                    patch.refund.push((d, 3));
                    patch.consume.push((a, k));
                }
            }
            Comm(j, k) | Uncomm(j, k) => {
                if matches!(r, Comm(..)) {
                    let a = cut_pair(j, k).one(pick);
                    let b = self.opp(port(a, 0)).node_u32();
                    let c = self.bath[j].one(pick);
                    let d = self.bath[k].one(pick);
                    self.transfer(
                        &mut patch,
                        &[port(a, 1), port(a, 2), port(b, 1), port(b, 2)],
                        &principals([b, d, a, c]),
                    );
                    patch.cut.push(port(a, 0));
                    patch.links.extend(square_edges([a, c, b, d]));
                    patch.consume.extend([(c, j), (d, k)]);
                } else {
                    let anchor = self.motifs[20 + 4 * j + k].one(pick);
                    let square = self.square(anchor).unwrap();
                    let [a, c, b, d] = square;
                    self.transfer(
                        &mut patch,
                        &principals([b, d, a, c]),
                        &[port(a, 1), port(a, 2), port(b, 1), port(b, 2)],
                    );
                    patch.cut.extend(square_edges(square).map(|(p, _)| p));
                    patch.links.push((port(a, 0), port(b, 0)));
                    patch.refund.extend([(c, j), (d, k)]);
                }
            }
        }
        self.apply(patch);
    }
    /// Direct Gillespie method. Only enabled embeddings enter the total hazard.
    /// A starved cut stays in the graph and acquires a clock as soon as its
    /// reservoir is replenished. None is an absorbing state.
    pub fn step(&mut self, cfg: SoupConditions, rng: &mut Random) -> Option<(f64, SoupRule)> {
        let mut clocks = Vec::with_capacity(48);
        let event = self.draw(cfg, rng, &mut clocks)?;
        self.fire(event.1, &mut |n| rng.index(n));
        Some(event)
    }
    fn draw(
        &self,
        cfg: SoupConditions,
        rng: &mut Random,
        clocks: &mut Vec<(SoupRule, f64)>,
    ) -> Option<(f64, SoupRule)> {
        assert!(cfg.volume.is_finite() && cfg.volume > 0.0);
        self.clocks(cfg, clocks);
        let total: f64 = clocks.iter().map(|e| e.1).sum();
        if total == 0.0 {
            return None;
        }
        let dt = -rng.unit().ln() / total;
        let mut x = rng.unit() * total;
        let &(rule, _) = clocks
            .iter()
            .find(|e| {
                x -= e.1;
                x <= 0.0
            })
            .unwrap_or(clocks.last().unwrap());
        Some((dt, rule))
    }
    /// (cell count, boundary count) for every component, including bare wires.
    pub fn components(&self) -> Vec<(usize, usize)> {
        let mut seen = vec![false; self.kinds.len()];
        let mut out = Vec::new();
        let mut work = Vec::new();
        for (i, &k) in self.kinds.iter().enumerate() {
            if seen[i] || k == CellKind::Free {
                continue;
            }
            seen[i] = true;
            work.push(i);
            let (mut n, mut f) = (0, 0);
            while let Some(id) = work.pop() {
                let k = self.kinds[id];
                if k.is_comb() {
                    n += 1;
                } else {
                    f += 1;
                }
                for &p in &self.ports[id][..k.port_count()] {
                    if !seen[p.node()] {
                        seen[p.node()] = true;
                        work.push(p.node());
                    }
                }
            }
            out.push((n, f));
        }
        out
    }
    // Canonical only over anonymous boundary caps. Skeleton labels are physical
    // microstate coordinates.
    fn state(&self) -> Vec<u32> {
        let mut key = vec![self.free_ports() as u32];
        for i in 0..self.mass {
            let k = self.kinds[i];
            key.push(k as u32);
            for &p in &self.ports[i][..k.port_count()] {
                key.push(if p.node() >= self.mass { u32::MAX } else { p.0 });
            }
        }
        key
    }
}

#[cfg(test)]
mod soup_tests {
    use super::*;
    fn check_graph(g: &WholeSoupNet) {
        let mut wires = 0;
        for (i, &k) in g.kinds.iter().enumerate() {
            for (s, &q) in g.ports[i][..k.port_count()].iter().enumerate() {
                let p = port(i as u32, s as u8);
                assert_ne!(p, q);
                assert_eq!(g.opp(q), p);
                if p < q {
                    assert!(g.wires.at.contains_key(&p.0));
                    wires += 1;
                }
            }
            if i < g.mass {
                let bath_count = g
                    .bath
                    .iter()
                    .filter(|b| b.at.contains_key(&(i as u32)))
                    .count();
                assert_eq!(bath_count, usize::from(k == CellKind::Free));
            }
        }
        assert_eq!(wires, g.wires.ids.len());
        let mut rebuilt = g.clone();
        rebuilt.motifs = std::array::from_fn(|_| Bag::default());
        for i in 0..g.mass {
            rebuilt.index_motifs(i as u32, true);
        }
        for (a, b) in rebuilt.motifs.iter().zip(&g.motifs) {
            assert_eq!(a.ids.len(), b.ids.len());
            assert!(a.ids.iter().all(|id| b.at.contains_key(id)));
        }
    }
    /// Enumerate the very same mixed-radix choices used by the live sampler.
    fn images(g: &WholeSoupNet, r: SoupRule, rate: f64) -> HashMap<Vec<u32>, (WholeSoupNet, f64)> {
        let mut digits = vec![];
        let mut radices = vec![];
        let mut out = HashMap::new();
        loop {
            let mut h = g.clone();
            let mut pos = 0;
            h.fire(r, &mut |n| {
                if digits.len() == pos {
                    digits.push(0);
                    radices.push(n);
                }
                assert_eq!(radices[pos], n);
                pos += 1;
                digits[pos - 1]
            });
            check_graph(&h);
            let hazard = rate / radices.iter().product::<usize>() as f64;
            out.entry(h.state()).or_insert((h, 0.0)).1 += hazard;
            let Some(i) = (0..digits.len())
                .rev()
                .find(|&i| digits[i] + 1 < radices[i])
            else {
                break;
            };
            digits[i] += 1;
            digits[i + 1..].fill(0);
        }
        out
    }
    fn weight(g: &WholeSoupNet, v: f64) -> f64 {
        let d: usize = g.kinds[..g.mass].iter().map(|k| k.port_count()).sum();
        let w = g.components().iter().filter(|&&(n, _)| n == 0).count();
        4.0_f64.powi(-(g.live_cells() as i32))
            * 2.0_f64.powi(g.bath[0].ids.len() as i32)
            * v.powi((g.free_ports() as i32 - d as i32) / 2)
            / (1..=w).map(|n| 2.0 * n as f64).product::<f64>()
    }
    fn inverse(a: SoupRule, b: SoupRule) -> bool {
        match (a, b) {
            (Anni(j), Coanni(k, _))
            | (Coanni(j, _), Anni(k))
            | (Eras(j), Coeras(k))
            | (Coeras(j), Eras(k)) => j == k,
            (Join(j, x), Split(k, y)) | (Split(j, x), Join(k, y)) => j == k && x == y,
            (Comm(i, j), Uncomm(k, l)) | (Uncomm(i, j), Comm(k, l)) => i == k && j == l,
            (Void, Covoid) | (Covoid, Void) => true,
            _ => false,
        }
    }
    fn assert_rule_balance(g: &WholeSoupNet, r: SoupRule) {
        let mut cfg = SoupConditions::closed(4.0);
        cfg.fuel = Some(0.0);
        cfg.binding = 4.0_f64.ln();
        let mut clocks = vec![];
        g.clocks(cfg, &mut clocks);
        let rate = clocks.iter().find(|e| e.0 == r).unwrap().1;
        let original = g.state();
        for (_, (h, q)) in images(g, r, rate) {
            h.clocks(cfg, &mut clocks);
            let mut back = 0.0;
            for &(s, hazard) in &clocks {
                if inverse(r, s)
                    && let Some((_, n)) = images(&h, s, hazard).get(&original)
                {
                    back += n;
                }
            }
            assert_eq!(weight(g, 4.0) * q, weight(&h, 4.0) * back, "{r:?} edge");
        }
    }
    #[test]
    fn annihilation_all_three_inverse_topologies_including_bare_wires() {
        let mut g = WholeSoupNet::new(Bath([2, 0, 0, 0]));
        g.seed(
            &[],
            4,
            &[(port(0, 0), port(1, 0)), (port(2, 0), port(3, 0))],
        );
        for sites in 0..=2 {
            assert_rule_balance(&g, Coanni(0, sites));
        }
    }
    #[test]
    fn local_balances_handles_aliases_caps_and_fuel() {
        let mut g = WholeSoupNet::new(Bath([2, 2, 1, 2]));
        g.seed(&[], 2, &[(port(0, 0), port(1, 0))]);
        assert_rule_balance(&g, Join(0, false));
        assert_rule_balance(&g, Join(1, false));
        assert_rule_balance(&g, Join(0, true));
        assert_rule_balance(&g, Covoid);
        g.fire(Covoid, &mut |_| 0);
        for k in 0..3 {
            assert_rule_balance(&g, Coeras(k));
        }
        g.fire(Coeras(1), &mut |_| 0);
        assert_rule_balance(&g, Eras(1));
        // One boundary wire lies wholly inside the old redex, another crosses it.
        let mut g = WholeSoupNet::new(Bath([2, 2, 0, 0]));
        g.seed(
            &KINDS[..2],
            0,
            &[
                (port(0, 0), port(1, 0)),
                (port(0, 1), port(1, 2)),
                (port(0, 2), port(1, 1)),
            ],
        );
        assert_rule_balance(&g, Comm(0, 1));
        g.fire(Comm(0, 1), &mut |_| 0);
        assert_rule_balance(&g, Uncomm(0, 1));
    }
    #[test]
    fn starved_comm_waits_for_a_distant_refund() {
        let mut g = WholeSoupNet::new(Bath([3, 2, 0, 0]));
        let cut = [
            (port(0, 0), port(1, 0)),
            (port(0, 1), port(0, 2)),
            (port(1, 1), port(1, 2)),
        ];
        let pair = g.seed(&KINDS[..2], 0, &cut);
        g.seed(&[CellKind::Con0; 2], 0, &cut);
        let mut clocks = vec![];
        let cfg = SoupConditions::closed(1.0);
        g.clocks(cfg, &mut clocks);
        assert!(!clocks.iter().any(|c| c.0 == Comm(0, 1)));
        g.fire(Anni(0), &mut |_| 0);
        assert_eq!(g.opp(port(pair[0], 0)), port(pair[1], 0));
        g.clocks(cfg, &mut clocks);
        assert!(clocks.iter().any(|c| c.0 == Comm(0, 1)));
        g.fire(Comm(0, 1), &mut |_| 0);
        check_graph(&g);
    }
    #[test]
    fn coannihilation_and_root_scission_open_tar() {
        let (g, tagged) = tar_fixture();
        assert_eq!(g.components().iter().filter(|&&c| c == (2, 0)).count(), 1);
        let target = tagged[0];
        // Insert the two switches across a tar wire and the eraser's free
        // wire, exposing an UNAPP site. Select the embedding that puts the
        // tagged principal at a free end after scission.
        for (_, (bridged, _)) in images(&g, Coanni(0, 2), 1.0) {
            if bridged.motifs[16].ids.is_empty() {
                continue;
            }
            for (_, (opened, _)) in images(&bridged, Split(0, false), 1.0) {
                if opened.opp(port(target, 0)).node() < g.mass {
                    continue;
                }
                for (_, (joined, _)) in images(&opened, Join(0, false), 1.0) {
                    if joined.motifs[0].ids.is_empty() {
                        continue;
                    }
                    if images(&joined, Anni(0), 1.0)
                        .values()
                        .any(|(h, _)| h.bath[0].at.contains_key(&target))
                    {
                        return;
                    }
                }
            }
        }
        panic!("no thermal path returning the original tar skeleton");
    }
    #[test]
    fn ideal_reservoir_sets_the_two_channel_cycle_affinity() {
        let mut g = WholeSoupNet::new(Bath([1, 0, 0, 0]));
        g.seed(&[], 2, &[(port(0, 0), port(1, 0))]);
        let mut cfg = SoupConditions::closed(4.0);
        cfg.fuel = Some(4.0_f64.ln());
        let mut c = vec![];
        g.clocks(cfg, &mut c);
        let rate = |c: &[(SoupRule, f64)], r| c.iter().find(|e| e.0 == r).unwrap().1;
        let up = rate(&c, Join(0, true)) / rate(&c, Join(0, false));
        g.fire(Join(0, true), &mut |_| 0);
        g.clocks(cfg, &mut c);
        assert_eq!(
            up * rate(&c, Split(0, false)) / rate(&c, Split(0, true)),
            4.0
        );
    }
    #[test]
    fn every_edge_of_four_eraser_class_balances_exactly() {
        let initial = WholeSoupNet::new(Bath([0, 0, 0, 4]));
        let mut seen = std::collections::HashSet::from([initial.state()]);
        let mut stack = vec![initial];
        while let Some(g) = stack.pop() {
            let mut clocks = vec![];
            g.clocks(SoupConditions::closed(4.0), &mut clocks);
            for (r, q) in clocks {
                assert_rule_balance(&g, r);
                for (key, (h, _)) in images(&g, r, q) {
                    if seen.insert(key) {
                        stack.push(h);
                    }
                }
            }
        }
        assert_eq!(seen.len(), 10); // empty + 6 single pairs + 3 perfect matchings
    }
}

/// Sample standard deviations across independent trajectories. Wall time includes
/// initialization and final observations for each trajectory.
fn ensemble(
    label: &str,
    seeds: usize,
    fields: &[&str],
    mut run: impl FnMut(usize, &mut Random) -> Vec<f64>,
) {
    let mut rows = Vec::new();
    for i in 0..seeds {
        let start = Instant::now();
        let mut rng = Random::new(0x7e4d_0000 + i as u64);
        let mut row = run(i, &mut rng);
        assert_eq!(row.len(), fields.len());
        row.push(start.elapsed().as_secs_f64());
        rows.push(row);
    }
    print!("{label} seeds={seeds}");
    for (j, name) in fields.iter().copied().chain(["wall_s"]).enumerate() {
        let avg = rows.iter().map(|r| r[j]).sum::<f64>() / seeds as f64;
        let sd =
            (rows.iter().map(|r| (r[j] - avg).powi(2)).sum::<f64>() / (seeds - 1) as f64).sqrt();
        print!(" {name}={avg:.7}±{sd:.7}");
    }
    println!();
}
fn edge_imbalance(c: &BTreeMap<(usize, usize), u64>) -> f64 {
    let mut residual = 0;
    for (&(a, b), &n) in c {
        if a < b || !c.contains_key(&(b, a)) {
            residual += n.abs_diff(*c.get(&(b, a)).unwrap_or(&0));
        }
    }
    residual as f64 / c.values().sum::<u64>() as f64
}
fn figure_experiment(seeds: usize, events: usize) {
    let start = Instant::now();
    let (a, b, ..) = fontana_figure7_fixtures();
    let g = FigureVessel::new(&[a.clone(), b.clone(), a, b])
        .unwrap()
        .compile();
    println!(
        "figure7 molecules=4 states={} compile_s={:.6}",
        g.water.len(),
        start.elapsed().as_secs_f64()
    );
    for (k, pump) in [(0.25, None), (1.0, None), (4.0, None), (1.0, Some(4.0))] {
        let stationary = g.gibbs(k * (-pump.unwrap_or(0.0_f64) / 2.0).exp());
        let exact = stationary
            .iter()
            .zip(&g.water)
            .map(|(p, &w)| p * w as f64 / 4.0)
            .sum::<f64>();
        let label = format!("figure7 K={k} mu={pump:?} exact_water={exact:.7}");
        ensemble(
            &label,
            seeds,
            &[
                "water",
                "occupation_TV",
                "edge_imbalance",
                "ester_J",
                "pump_J",
                "flux_sigma",
            ],
            |_, rng| {
                let s = g.sample(k, pump, events, rng);
                let water = s
                    .occupation
                    .iter()
                    .zip(&g.water)
                    .map(|(p, &w)| p * w as f64 / 4.0)
                    .sum();
                let tv = s
                    .occupation
                    .iter()
                    .zip(&stationary)
                    .map(|(p, q)| (p - q).abs())
                    .sum::<f64>()
                    / 2.0;
                let [[e, h], [i, o]] = s.flux_counts.map(|r| r.map(|n| n as f64 / s.time));
                let prod = |x: f64, y: f64| if x == y { 0.0 } else { (x - y) * (x / y).ln() };
                let sigma: f64 = s
                    .event_counts_by_step
                    .values()
                    .map(|&[up, down]| prod(up as f64 / s.time, down as f64 / s.time))
                    .sum();
                vec![
                    water,
                    tv,
                    edge_imbalance(&s.crossings),
                    e - h,
                    o - i,
                    sigma,
                ]
            },
        );
    }
}
fn balance_experiment(seeds: usize, events: usize) {
    ensemble(
        "four_erasers V=4",
        seeds,
        &[
            "states",
            "occupation_TV",
            "edge_imbalance",
            "named_edge_forward",
            "named_edge_reverse",
            "cycle_edge_net_per_time",
        ],
        |_, rng| {
            let mut g = WholeSoupNet::new(Bath([0, 0, 0, 4]));
            let cfg = SoupConditions::closed(4.0);
            let mut ids = HashMap::from([(g.state(), 0usize)]);
            let mut occupancy: BTreeMap<usize, (f64, usize)> = BTreeMap::new();
            let mut counts = BTreeMap::new();
            let mut time = 0.0;
            let mut i = 0;
            let mut clocks = vec![];
            // A particular edge of a four-state cycle: empty <-> the first named dimer.
            let mut witness = g.clone();
            witness.fire(Covoid, &mut |_| 0);
            let single = witness.state();
            for step in 0..events + events / 5 {
                let (dt, r) = g.draw(cfg, rng, &mut clocks).unwrap();
                if step >= events / 5 {
                    time += dt;
                    occupancy.entry(i).or_insert((0.0, g.live_cells() / 2)).0 += dt;
                }
                g.fire(r, &mut |n| rng.index(n));
                let n = ids.len();
                let j = *ids.entry(g.state()).or_insert(n);
                if step >= events / 5 {
                    *counts.entry((i, j)).or_insert(0) += 1;
                }
                i = j;
            }
            let z = 1.0 + 6.0 / 4.0 + 3.0 / 16.0;
            let mut tv = 0.0;
            let mut exact_visited = 0.0;
            for &(t, m) in occupancy.values() {
                let p = 4.0f64.powi(-(m as i32)) / z;
                tv += (t / time - p).abs();
                exact_visited += p;
            }
            let (forward, reverse) = ids.get(&single).map_or((0.0, 0.0), |&j| {
                (
                    *counts.get(&(0, j)).unwrap_or(&0) as f64,
                    *counts.get(&(j, 0)).unwrap_or(&0) as f64,
                )
            });
            vec![
                ids.len() as f64,
                (tv + 1.0 - exact_visited) / 2.0,
                edge_imbalance(&counts),
                forward,
                reverse,
                (forward - reverse) / time,
            ]
        },
    );
}
fn tar_fixture() -> (WholeSoupNet, Vec<u32>) {
    let mut g = WholeSoupNet::new(Bath([4, 0, 0, 3]));
    let ids = g.seed(
        &[CellKind::Con0; 2],
        0,
        &[
            (port(0, 0), port(1, 1)),
            (port(1, 0), port(0, 1)),
            (port(0, 2), port(1, 2)),
        ],
    );
    g.seed_package(&Package::era());
    (g, ids)
}
fn tar_experiment(seeds: usize) {
    ensemble(
        "two_cell_tar V=3",
        seeds,
        &[
            "forward_absorbing",
            "both_refunded",
            "first_refund_time",
            "both_refund_time",
        ],
        |_, rng| {
            let (mut g, ids) = tar_fixture();
            let mut cfg = SoupConditions::closed(3.0);
            cfg.reversible = false;
            let absorbing = g.step(cfg, rng).is_none();
            assert!(absorbing);
            cfg.reversible = true;
            let mut refunded = [false; 2];
            let mut time = 0.0;
            let mut first = 0.0;
            let mut clocks = vec![];
            // Stop at the observed first passage. Censoring at fixed physical time
            // keeps a failed prediction visible as a reported fraction.
            let horizon = 2000.0;
            while time < horizon && !refunded.iter().all(|&x| x) {
                let (dt, r) = g.draw(cfg, rng, &mut clocks).unwrap();
                if time + dt > horizon {
                    time = horizon;
                    break;
                }
                time += dt;
                g.fire(r, &mut |n| rng.index(n));
                for (n, &id) in ids.iter().enumerate() {
                    if g.kind(id).is_none() {
                        refunded[n] = true;
                        if first == 0.0 {
                            first = time;
                        }
                    }
                }
            }
            vec![
                absorbing as u8 as f64,
                refunded.iter().all(|&x| x) as u8 as f64,
                if first == 0.0 { horizon } else { first },
                time,
            ]
        },
    );
}
fn drive_experiment(seeds: usize, events: usize) {
    for mu in [0.0, 4.0] {
        ensemble(
            &format!("soup V=8 mu={mu}"),
            seeds,
            &[
                "star_APP_J",
                "passive_APP_J",
                "sigma",
                "ground_bath",
                "star_bath",
                "live",
                "bare_wires",
                "mass_1",
                "mass_2_4",
                "mass_5_16",
                "mass_17plus",
                "first_half_J",
                "second_half_J",
            ],
            |seed, rng| {
                let mut g = WholeSoupNet::new(Bath([8, 4, 4, 8]));
                let mut cfg = SoupConditions::closed(8.0);
                cfg.fuel = Some(mu);
                g.seed_package(&Package::delta_duplicator());
                g.seed_package(&Package::era());
                // Start alternate trajectories with extra free ends.
                if seed % 2 != 0 {
                    g.seed(
                        &[],
                        4,
                        &[(port(0, 0), port(1, 0)), (port(2, 0), port(3, 0))],
                    );
                }
                let mut times = [0.0; 2];
                let mut star = [0i64; 2];
                let mut app = 0i64;
                let mut moments = [0.0; 8];
                let mut clocks = vec![];
                let burn = events / 2;
                for i in 0..burn + events {
                    let (dt, r) = g.draw(cfg, rng, &mut clocks).unwrap();
                    if i >= burn {
                        let h = usize::from(i - burn >= events / 2);
                        times[h] += dt;
                        match r {
                            Join(0, true) => star[h] += 1,
                            Split(0, true) => star[h] -= 1,
                            Join(0, false) => app += 1,
                            Split(0, false) => app -= 1,
                            _ => (),
                        }
                        moments[0] += dt * g.bath[0].n() * cfg.ground_fraction(0);
                        moments[1] += dt * g.bath[0].n() * (1.0 - cfg.ground_fraction(0));
                        moments[2] += dt * g.live_cells() as f64;
                        for (n, _) in g.components() {
                            let bin = match n {
                                0 => 3,
                                1 => 4,
                                2..=4 => 5,
                                5..=16 => 6,
                                _ => 7,
                            };
                            moments[bin] += dt * n.max(1) as f64;
                        }
                    }
                    g.fire(r, &mut |n| rng.index(n));
                }
                let t = times.iter().sum::<f64>();
                let j = star.iter().sum::<i64>() as f64 / t;
                let mut row = vec![j, app as f64 / t, mu * j];
                row.extend(moments[..4].iter().map(|&x| x / t));
                row.extend(moments[4..].iter().map(|&x| x / moments[2]));
                row.extend([star[0] as f64 / times[0], star[1] as f64 / times[1]]);
                row
            },
        );
    }
}
fn scale_experiment(seeds: usize, events: usize, live: usize) {
    ensemble(
        &format!("scale initial_live={live} events={events}"),
        seeds,
        &[
            "final_live",
            "min_live",
            "components",
            "largest",
            "physical_time",
            "events_per_s",
            "setup_s",
        ],
        |_, rng| {
            let init = Instant::now();
            let n = (live as u64).div_ceil(4);
            let mut g = WholeSoupNet::new(Bath([2 * n, 2 * n, 2 * n, 2 * n]));
            let packages = [Package::identity(), Package::root_dup(), Package::era()];
            let mut done = 0;
            while done + 4 <= live {
                g.seed(
                    &KINDS[..2],
                    0,
                    &[
                        (port(0, 0), port(1, 0)),
                        (port(0, 1), port(0, 2)),
                        (port(1, 1), port(1, 2)),
                    ],
                );
                g.seed_package(&packages[1]);
                g.seed_package(&packages[2]);
                done += 4;
            }
            for p in packages.iter().cycle().take(live - done) {
                g.seed_package(p);
            }
            assert_eq!(g.live_cells(), live);
            let setup = init.elapsed().as_secs_f64();
            let start = Instant::now();
            let mut clocks = vec![];
            let mut time = 0.0;
            let mut minimum = live;
            let cfg = SoupConditions::closed(n as f64);
            for _ in 0..events {
                let (dt, r) = g.draw(cfg, rng, &mut clocks).unwrap();
                time += dt;
                g.fire(r, &mut |n| rng.index(n));
                minimum = minimum.min(g.live_cells());
            }
            let speed = events as f64 / start.elapsed().as_secs_f64();
            let sizes = g.components();
            assert_eq!(sizes.iter().map(|e| e.0).sum::<usize>(), g.live_cells());
            vec![
                g.live_cells() as f64,
                minimum as f64,
                sizes.len() as f64,
                sizes.iter().map(|e| e.0).max().unwrap_or(0) as f64,
                time,
                speed,
                setup,
            ]
        },
    );
}

/// CLI: thermo MODE [independent seeds] [measured jumps] [initial cells for scale].
pub fn experiment(args: &[String]) -> Result<(), String> {
    const USAGE: &str = "alchemy thermo [all|fig7|bulk|balance|tar|drive|scale] [seeds>=2] [events>=2] [scale_live>=4]";
    let mode = args.first().map_or("all", String::as_str);
    if matches!(mode, "help" | "--help" | "-h") {
        println!("{USAGE}");
        return Ok(());
    }
    if !matches!(
        mode,
        "all" | "fig7" | "bulk" | "balance" | "tar" | "drive" | "scale"
    ) || args.len() > 4
    {
        return Err(USAGE.into());
    }
    let number = |i: usize, default, min| -> Result<usize, String> {
        let x = match args.get(i) {
            Some(s) => s.parse::<usize>().map_err(|_| USAGE)?,
            None => default,
        };
        if x >= min { Ok(x) } else { Err(USAGE.into()) }
    };
    let seeds = number(1, 4, 2)?;
    let events = number(2, 100_000, 2)?;
    let live = number(3, 100_000, 4)?;
    if mode == "all" || mode == "fig7" {
        figure_experiment(seeds, events);
    }
    if mode == "all" || mode == "bulk" {
        bulk_experiment(seeds, events, live);
    }
    if mode == "all" || mode == "balance" {
        balance_experiment(seeds, events);
    }
    if mode == "all" || mode == "tar" {
        tar_experiment(seeds);
    }
    if mode == "all" || mode == "drive" {
        drive_experiment(seeds, events);
    }
    if mode == "all" || mode == "scale" {
        scale_experiment(seeds, events, live);
    }
    Ok(())
}

/// Complete exchange-invariant key for a connected net with ordered formula leaves.
/// Once a start conclusion is fixed, axiom neighbors are visited in leaf order.
fn species_key(net: &ProofNet) -> ProofNet {
    let off = net.conclusion_leaf_offsets();
    let mut owner = Vec::new();
    for (i, f) in net.conclusions.iter().enumerate() {
        owner.extend(std::iter::repeat_n(i, f.leaves()));
    }
    let mut best: Option<ProofNet> = None;
    for (start, f) in net.conclusions.iter().enumerate() {
        if Some(f) != net.conclusions.iter().min() {
            continue;
        }
        let mut seen = vec![false; off.len()];
        seen[start] = true;
        let mut order = vec![start];
        let mut i = 0;
        let mut leaves = Vec::new();
        while i < order.len() {
            let r = order[i];
            i += 1;
            for x in off[r]..off[r] + net.conclusions[r].leaves() {
                leaves.push(x);
                let q = owner[net.partner[x]];
                if !seen[q] {
                    seen[q] = true;
                    order.push(q);
                }
            }
        }
        let mut rank = vec![0; leaves.len()];
        for (i, &x) in leaves.iter().enumerate() {
            rank[x] = i;
        }
        let p = ProofNet {
            conclusions: order.iter().map(|&r| net.conclusions[r].clone()).collect(),
            partner: leaves.iter().map(|&x| rank[net.partner[x]]).collect(),
        };
        if best
            .as_ref()
            .is_none_or(|b| (&p.conclusions, &p.partner) < (&b.conclusions, &b.partner))
        {
            best = Some(p);
        }
    }
    best.expect("nonempty connected proof")
}

#[derive(Clone, Copy)]
struct BulkChannel {
    input: [usize; 2],
    output: [usize; 2],
    sites: u64,
    water_change: i32,
}

/// Exact population projection of the occurrence-labeled CTMC. Discover the
/// structural channels for a pair on its first encounterable collision.
pub struct FigurePopulation {
    species: Vec<ProofNet>,
    counts: Vec<u64>,
    pairs: std::collections::HashSet<[usize; 2]>,
    channels: Vec<BulkChannel>,
    water: u64,
}
impl FigurePopulation {
    pub fn new(nets: &[(ProofNet, u64)]) -> Result<Self, String> {
        let mut v = Self {
            species: vec![],
            counts: vec![],
            pairs: Default::default(),
            channels: vec![],
            water: 0,
        };
        for (p, n) in nets {
            p.verify_danos_regnier(false)
                .map_err(|e| format!("{e:?}"))?;
            if p.conclusions.is_empty() {
                return Err("empty proof-net".into());
            }
            let i = v.intern(p);
            v.counts[i] += n;
            if p.is_eta_identity() {
                v.water += n;
            }
        }
        v.discover();
        Ok(v)
    }
    fn intern(&mut self, p: &ProofNet) -> usize {
        let key = species_key(p);
        if let Some(i) = self.species.iter().position(|p| p == &key) {
            return i;
        }
        self.counts.push(0);
        self.species.push(key);
        self.species.len() - 1
    }
    fn discover(&mut self) {
        for j in 0..self.species.len() {
            if self.counts[j] == 0 {
                continue;
            }
            for i in 0..=j {
                if self.counts[i] <= u64::from(i == j) || !self.pairs.insert([i, j]) {
                    continue;
                }
                let v =
                    FigureVessel::new(&[self.species[i].clone(), self.species[j].clone()]).unwrap();
                let mut groups = BTreeMap::new();
                for (s, _) in v.neighbors(&v.initial) {
                    let m = v.molecules(&s);
                    let mut output = [self.intern(&m[0].net), self.intern(&m[1].net)];
                    output.sort_unstable();
                    if output != [i, j] {
                        *groups.entry(output).or_insert(0) += 1;
                    }
                }
                let waters = |ids: [usize; 2]| {
                    ids.iter()
                        .filter(|&&s| self.species[s].is_eta_identity())
                        .count() as i32
                };
                for (output, sites) in groups {
                    self.channels.push(BulkChannel {
                        input: [i, j],
                        output,
                        sites,
                        water_change: waters(output) - waters([i, j]),
                    });
                }
            }
        }
    }
    fn rates(&self, k: f64, volume: f64, out: &mut Vec<f64>) {
        out.clear();
        for c in &self.channels {
            let [i, j] = c.input;
            let pairs = if i == j {
                self.counts[i] as f64 * self.counts[i].saturating_sub(1) as f64 / 2.0
            } else {
                self.counts[i] as f64 * self.counts[j] as f64
            };
            out.push(pairs * c.sites as f64 * k.powf(c.water_change as f64 / 2.0) / volume);
        }
    }
    pub fn step(&mut self, k: f64, volume: f64, rng: &mut Random) -> Option<f64> {
        self.jump(k, volume, rng, &mut Vec::new())
    }
    fn jump(&mut self, k: f64, volume: f64, rng: &mut Random, rates: &mut Vec<f64>) -> Option<f64> {
        assert!(k.is_finite() && k > 0.0 && volume.is_finite() && volume > 0.0);
        self.rates(k, volume, rates);
        let total: f64 = rates.iter().sum();
        if total == 0.0 {
            return None;
        }
        let dt = -rng.unit().ln() / total;
        let mut x = rng.unit() * total;
        let idx = rates
            .iter()
            .position(|&r| {
                x -= r;
                x < 0.0
            })
            .unwrap_or_else(|| rates.iter().rposition(|&r| r > 0.0).unwrap());
        let c = self.channels[idx];
        let mut discover = false;
        for i in c.input {
            self.counts[i] -= 1;
        }
        for i in c.output {
            self.counts[i] += 1;
            discover |= self.counts[i] <= 2;
        }
        self.water = self
            .water
            .checked_add_signed(c.water_change as i64)
            .unwrap();
        if discover {
            self.discover();
        }
        Some(dt)
    }
    pub fn water_count(&self) -> u64 {
        self.water
    }
}
fn bulk_experiment(seeds: usize, events: usize, n: usize) {
    let copies = (n / 2) as u64;
    let (a, b, ..) = fontana_figure7_fixtures();
    ensemble(
        &format!("bulk_figure7 N={} K=1", copies * 2),
        seeds,
        &["water", "species", "physical_time", "events_per_s"],
        |_, rng| {
            let mut v = FigurePopulation::new(&[(a.clone(), copies), (b.clone(), copies)]).unwrap();
            let mut rates = vec![];
            for _ in 0..4 * n {
                v.jump(1.0, n as f64, rng, &mut rates).unwrap();
            }
            let start = Instant::now();
            let mut t = 0.0;
            let mut water = 0.0;
            for _ in 0..events {
                let old = v.water_count();
                let dt = v.jump(1.0, n as f64, rng, &mut rates).unwrap();
                t += dt;
                water += dt * old as f64;
            }
            vec![
                water / (t * (2 * copies) as f64),
                v.species.len() as f64,
                t,
                events as f64 / start.elapsed().as_secs_f64(),
            ]
        },
    );
}
#[cfg(test)]
mod bulk_tests {
    use super::*;
    #[test]
    fn population_propensities_are_the_labeled_projection() {
        let (a, b, ..) = fontana_figure7_fixtures();
        let v = FigureVessel::new(&[a.clone(), a, b.clone(), b]).unwrap();
        let g = v.compile();
        let mut stack = vec![v.initial.clone()];
        let mut seen = std::collections::HashSet::new();
        while let Some(s) = stack.pop() {
            if !seen.insert(s.clone()) {
                continue;
            }
            let mols = v.molecules(&s);
            let p =
                FigurePopulation::new(&mols.iter().map(|m| (m.net.clone(), 1)).collect::<Vec<_>>())
                    .unwrap();
            let w = p.water as i32;
            let mut microscopic = BTreeMap::new();
            for (next, _) in v.neighbors(&s) {
                let d = v
                    .molecules(&next)
                    .iter()
                    .filter(|m| m.net.is_eta_identity())
                    .count() as i32
                    - w;
                if d != 0 {
                    *microscopic.entry(d).or_insert(0.0) += 2.0f64.powi(d);
                }
                stack.push(next);
            }
            let mut rates = vec![];
            p.rates(4.0, 1.0, &mut rates);
            let mut projected = BTreeMap::new();
            for (c, q) in p.channels.iter().zip(rates) {
                if q > 0.0 && c.water_change != 0 {
                    *projected.entry(c.water_change).or_insert(0.0) += q;
                }
            }
            assert_eq!(microscopic, projected);
        }
        assert_eq!(seen.len(), g.water.len());
    }
}
