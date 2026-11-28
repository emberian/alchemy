//! Continuous-time reversible Figure 7 and whole-soup port graph dynamics.
use crate::inet::{Bath, CellKind, Package, Port};
use crate::mll::{Formula, ProofNet, fontana_figure7_fixtures, react_fontana_fig7};
use std::collections::{BTreeMap, HashMap};
use std::time::Instant;

/// SplitMix64, with open-interval uniforms for exponential holding times.
pub struct Random(u64);
impl Random {
    pub fn new(seed: u64) -> Self { Self(seed) }
    fn word(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }
    fn unit(&mut self) -> f64 { ((self.word() >> 12) as f64 + 0.5) / ((1u64 << 52) as f64) }
    fn index(&mut self, n: usize) -> usize {
        assert!(n > 0);
        let n = n as u64;
        loop {
            let x = self.word() as u128 * n as u128;
            if x as u64 >= n.wrapping_neg() % n { return (x >> 64) as usize; }
        }
    }
    fn pair(&mut self, n: usize) -> (usize, usize) {
        let i = self.index(n);
        let j = self.index(n - 1);
        (i, j + usize::from(j >= i))
    }
}

#[derive(Clone)]
struct Molecule { roots: Vec<usize>, net: ProofNet }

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
        let mut v = Self { formulas: vec![], offsets: vec![], owner: vec![], literals: vec![], initial: vec![] };
        for net in nets {
            net.verify_danos_regnier(false)?;
            let base = v.initial.len();
            v.initial.extend(net.partner.iter().map(|p| base + p));
            for f in &net.conclusions {
                v.offsets.push(v.literals.len());
                v.owner.extend(std::iter::repeat_n(v.formulas.len(), f.leaves()));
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
            if seen[start] { continue; }
            let mut roots = vec![start];
            seen[start] = true;
            let mut i = 0;
            while i < roots.len() {
                let r = roots[i];
                i += 1;
                for &mate in &state[self.offsets[r]..self.offsets[r]+self.formulas[r].leaves()] {
                    let q = self.owner[mate];
                    if !seen[q] { seen[q] = true; roots.push(q); }
                }
            }
            roots.sort_unstable();
            let leaves: Vec<_> = roots.iter().flat_map(|&r| self.offsets[r]..self.offsets[r]+self.formulas[r].leaves()).collect();
            for (i, &p) in leaves.iter().enumerate() { remap[p] = i; }
            let net = ProofNet {
                conclusions: roots.iter().map(|&r| self.formulas[r].clone()).collect(),
                partner: leaves.iter().map(|&p| remap[state[p]]).collect(),
            };
            out.push(Molecule { roots, net });
        }
        out
    }
    fn splice(&self, state: &[usize], a: &Molecule, i: usize, b: &Molecule, j: usize) -> Option<Vec<usize>> {
        let products = react_fontana_fig7(&a.net, i, &b.net, j)?;
        if products.len() != 2 { return None; }
        let (r, s) = (a.roots[i], b.roots[j]);
        let mut next = state.to_vec();
        for k in 0..self.formulas[r].leaves() {
            let (p, q) = (self.offsets[r]+k, self.offsets[s]+k);
            let (x, y) = (next[p], next[q]);
            if x == q { return None; } // a scalar cut loop
            next[x] = y; next[y] = x; next[p] = q; next[q] = p;
        }
        Some(next)
    }

    /// Undo the leaf splices in reverse order. An earlier insertion may cut a wire
    /// incident to an already inserted leaf, exactly recovering internal axiom links.
    fn unsplice(&self, state: &mut [usize], cut: [usize; 2], edges: &mut Vec<(usize,usize)>,
                remaining: usize, target: &[usize], out: &mut Vec<Vec<usize>>) {
        if remaining == 0 {
            let mols = self.molecules(state);
            let locate = |r| mols.iter().find_map(|m| m.roots.binary_search(&r).ok().map(|i| (m,i))).unwrap();
            let ((a,i),(b,j)) = (locate(cut[0]), locate(cut[1]));
            if a.roots != b.roots && a.net.verify_danos_regnier(false).is_ok()
                && b.net.verify_danos_regnier(false).is_ok()
                && self.splice(state,a,i,b,j).as_deref() == Some(target) {
                out.push(state.to_vec());
            }
            return;
        }
        let k = remaining-1;
        let (p,q) = (self.offsets[cut[0]]+k, self.offsets[cut[1]]+k);
        for s in 0..edges.len() {
            let orig = edges[s];
            let (mut x,mut y) = orig;
            if self.literals[x].0 != self.literals[p].0 { continue; }
            if self.literals[x] == self.literals[p] { std::mem::swap(&mut x,&mut y); }
            state[x]=p; state[p]=x; state[y]=q; state[q]=y;
            edges[s]=(x,p); edges.push((y,q));
            self.unsplice(state,cut,edges,k,target,out);
            edges.pop(); edges[s]=orig;
            state[x]=y; state[y]=x; state[p]=q; state[q]=p;
        }
    }
    fn neighbors(&self, state: &[usize]) -> Vec<(Vec<usize>,bool)> {
        let mols = self.molecules(state);
        let mut out = Vec::new();
        for (ai,a) in mols.iter().enumerate() {
            for b in &mols[ai+1..] {
                for i in 0..a.roots.len() {
                    for j in 0..b.roots.len() {
                        if let Some(next) = self.splice(state,a,i,b,j) && next != state {
                            out.push((next,true));
                        }
                    }
                }
                for (w,p) in [(a,b),(b,a)] {
                    if !w.net.is_eta_identity() { continue; }
                    let mut edges = Vec::new();
                    for &r in &p.roots {
                        for x in self.offsets[r]..self.offsets[r]+self.formulas[r].leaves() {
                            if x < state[x] { edges.push((x,state[x])); }
                        }
                    }
                    let mut precursors = Vec::new();
                    self.unsplice(&mut state.to_vec(),[w.roots[0],w.roots[1]],&mut edges,
                                  self.formulas[w.roots[0]].leaves(),state,&mut precursors);
                    out.extend(precursors.into_iter().map(|s|(s,false)));
                }
            }
        }
        out
    }

    /// Enumerate the reachable finite labeled class once, including parallel
    /// site channels. For small vessels this also gives the exact partition sum.
    pub fn compile(&self) -> FigureNetwork {
        let mut ids = HashMap::from([(self.initial.clone(),0)]);
        let mut states = vec![self.initial.clone()];
        let mut water = Vec::new();
        let mut adjacency = Vec::new();
        let mut i = 0;
        while i < states.len() {
            water.push(self.molecules(&states[i]).iter().filter(|m| m.net.is_eta_identity()).count());
            let mut counts = BTreeMap::new();
            for (s,forward) in self.neighbors(&states[i]) {
                let id = *ids.entry(s.clone()).or_insert_with(|| {states.push(s); states.len()-1});
                *counts.entry((id,forward)).or_insert(0usize) += 1;
            }
            adjacency.push(counts);
            i+=1;
        }
        FigureNetwork { adjacency,water }
    }
}

pub struct FigureNetwork {
    adjacency: Vec<BTreeMap<(usize,bool),usize>>,
    water: Vec<usize>,
}

impl FigureNetwork {
    /// Fuel exchanges one product pair for the matched precursor pair. It has
    /// its own reverse and consumes work mu/T per water removed.
    fn clocks(&self, equilibrium: f64, pump: Option<f64>) -> Vec<Vec<(usize,f64,bool,i32)>> {
        assert!(equilibrium.is_finite() && equilibrium > 0.0);
        self.adjacency.iter().enumerate().map(|(i,edges)| {
            let mut clocks = Vec::new();
            for (&(j,_),&count) in edges {
                let dw = self.water[j] as i32 - self.water[i] as i32;
                let k = count as f64 * equilibrium.powf(dw as f64/2.0);
                clocks.push((j,k,false,dw));
                if let Some(mu) = pump && dw != 0 {
                    clocks.push((j,k*(-mu*dw as f64/2.0).exp(),true,dw));
                }
            }
            clocks
        }).collect()
    }
    pub fn gibbs(&self, equilibrium: f64) -> Vec<f64> {
        let weights: Vec<_> = self.water.iter().map(|&w| equilibrium.powi(w as i32)).collect();
        let z: f64 = weights.iter().sum();
        weights.iter().map(|w|w/z).collect()
    }
}

#[derive(Debug)]
pub struct FigureSample {
    pub occupation: Vec<f64>,
    pub time: f64,
    /// Esterification and water-removal exchange, each [water increases, decreases].
    pub flux_counts: [[u64;2];2],
    pub crossings: BTreeMap<(usize,usize),u64>,
}

impl FigureNetwork {
    pub fn sample(&self, equilibrium: f64, pump: Option<f64>, events: usize, rng: &mut Random) -> FigureSample {
        let clocks = self.clocks(equilibrium,pump);
        let total: Vec<f64> = clocks.iter().map(|row|row.iter().map(|e|e.1).sum()).collect();
        let mut sample = FigureSample { occupation: vec![0.0; clocks.len()], time:0.0,
                                      flux_counts:[[0;2];2], crossings:BTreeMap::new() };
        let mut i = 0;
        let burn = events/5;
        for s in 0..burn+events {
            if total[i] == 0.0 { sample.occupation[i]=1.0; return sample; }
            let dt = -rng.unit().ln()/total[i];
            let mut pos = rng.unit()*total[i];
            let &(j,_,exchange,dw) = clocks[i].iter().find(|e| { pos -= e.1; pos <= 0.0 }).unwrap_or(clocks[i].last().unwrap());
            if s >= burn {
                sample.time+=dt; sample.occupation[i]+=dt;
                *sample.crossings.entry((i,j)).or_default()+=1;
                sample.flux_counts[exchange as usize][(dw<0) as usize]+=dw.unsigned_abs() as u64;
            }
            i=j;
        }
        for p in &mut sample.occupation { *p/=sample.time; }
        sample
    }
}

#[cfg(test)]
mod proof_tests {
    use super::*;
    fn check_reverses(v: &FigureVessel) -> FigureNetwork {
        let g=v.compile();
        for (i,row) in g.adjacency.iter().enumerate() {
            for (&(j,f),n) in row {
                assert_eq!(g.adjacency[j].get(&(i,!f)),Some(n),"microscopic witness count");
                // K=4, use integer weights and square-root factors cleared of denominators.
                let (wi,wj)=(g.water[i],g.water[j]);
                assert_eq!((1u128 << (2*wi+2*wj.saturating_sub(wi)))*(*n as u128),
                           (1u128 << (2*wj+2*wi.saturating_sub(wj)))*(g.adjacency[j][&(i,!f)] as u128));
            }
        }
        g
    }
    #[test] fn figure7_labeled_class_is_reversible() {
        let (a,b,..)=fontana_figure7_fixtures();
        let v=FigureVessel::new(&[a.clone(),b.clone(),a,b]).unwrap();
        let g=check_reverses(&v);
        assert!(g.water.len()>3 && g.water.contains(&2));
        let p=g.gibbs(4.0); let q=g.clocks(4.0,None);
        for (i,row) in q.iter().enumerate() {
            for &(j,_,_,_) in row {
                let rate=|a:usize,b:usize| q[a].iter().filter(|e|e.0==b).map(|e|e.1).sum::<f64>();
                assert_eq!(p[i]*rate(i,j),p[j]*rate(j,i));
            }
        }
    }
    #[test] fn internal_links_and_two_water_product() {
        let f=Formula::par(Formula::pos(0),Formula::neg(0));
        let a=ProofNet{conclusions:vec![f.clone()],partner:vec![1,0]};
        let b=ProofNet{conclusions:vec![f.dual(),Formula::pos(0),Formula::neg(0)],partner:vec![2,3,0,1]};
        let v=FigureVessel::new(&[a,b]).unwrap();
        let g=check_reverses(&v);
        assert!(g.water.contains(&2));
    }
}
