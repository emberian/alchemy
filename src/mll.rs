//! Multiplicative Linear Logic (`MLL⁻` and `MLL_MIX`) proof-nets and Fontana's MC2 rules.
//!
//! Implements both reaction rules written down in Walter Fontana & Leo W. Buss (1996),
//! *The Barrier of Objects: From Dynamical Systems to Bounded Organizations*
//! (IIASA WP-96-027, §2.3 & Appendix C.3.2):
//! - **Rule A (`react_orthodox_cut`)**: Connect dual conclusion sites `ψ` and `ψ⊥` by a
//!   `cut` link, propagate local `⊗/⅋` annihilations and atomic identity wire splices,
//!   extract connected components (with optional Girard root `⊗`-cleavage).
//! - **Rule B (`react_fontana_fig7`)**: Detach the cut-formula subtrees `ψ` and `ψ⊥` at
//!   their literal leaves, splice external endpoints `u_k ↔ v_k`, and retain the
//!   re-linked cut-formula pair as a second product proof-net (`⊢ ψ, ψ⊥`, "water").

use std::collections::VecDeque;
use std::fmt;

/// Negation-normal-form `MLL⁻` formula over integer atom identifiers.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Formula {
    Pos(u16),
    Neg(u16),
    Tensor(Box<Formula>, Box<Formula>),
    Par(Box<Formula>, Box<Formula>),
}

impl Formula {
    pub fn pos(a: u16) -> Self {
        Self::Pos(a)
    }

    pub fn neg(a: u16) -> Self {
        Self::Neg(a)
    }

    pub fn tensor(p: Self, q: Self) -> Self {
        Self::Tensor(Box::new(p), Box::new(q))
    }

    pub fn par(p: Self, q: Self) -> Self {
        Self::Par(Box::new(p), Box::new(q))
    }

    /// Involutive De Morgan linear negation `(·)⊥`.
    pub fn dual(&self) -> Self {
        match self {
            Self::Pos(a) => Self::Neg(*a),
            Self::Neg(a) => Self::Pos(*a),
            Self::Tensor(p, q) => Self::par(p.dual(), q.dual()),
            Self::Par(p, q) => Self::tensor(p.dual(), q.dual()),
        }
    }

    /// Number of literal leaves `ℓ(ψ) >= 1`.
    pub fn leaves(&self) -> usize {
        match self {
            Self::Pos(_) | Self::Neg(_) => 1,
            Self::Tensor(p, q) | Self::Par(p, q) => p.leaves() + q.leaves(),
        }
    }

    /// `(tensor_gates, par_gates)` inside this formula tree.
    pub fn gate_counts(&self) -> (usize, usize) {
        match self {
            Self::Pos(_) | Self::Neg(_) => (0, 0),
            Self::Tensor(p, q) => {
                let (pt, pp) = p.gate_counts();
                let (qt, qp) = q.gate_counts();
                (1 + pt + qt, pp + qp)
            }
            Self::Par(p, q) => {
                let (pt, pp) = p.gate_counts();
                let (qt, qp) = q.gate_counts();
                (pt + qt, 1 + pp + qp)
            }
        }
    }

    /// Append flattened left-to-right literals `(atom_id, is_positive)` to `out`.
    pub fn collect_leaves(&self, out: &mut Vec<(u16, bool)>) {
        match self {
            Self::Pos(a) => out.push((*a, true)),
            Self::Neg(a) => out.push((*a, false)),
            Self::Tensor(p, q) | Self::Par(p, q) => {
                p.collect_leaves(out);
                q.collect_leaves(out);
            }
        }
    }
}

fn atom_name(a: u16) -> String {
    if a < 26 {
        ((b'A' + a as u8) as char).to_string()
    } else {
        format!("X{}", a)
    }
}

impl fmt::Debug for Formula {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl fmt::Display for Formula {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Pos(a) => write!(f, "{}", atom_name(*a)),
            Self::Neg(a) => write!(f, "{}⊥", atom_name(*a)),
            Self::Tensor(p, q) => write!(f, "({} ⊗ {})", p, q),
            Self::Par(p, q) => write!(f, "({} ⅋ {})", p, q),
        }
    }
}

/// Violation of the Danos–Regnier switching criterion.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DrError {
    PartnerLengthMismatch {
        expected: usize,
        got: usize,
    },
    PartnerOutOfBounds {
        idx: usize,
        target: usize,
    },
    PartnerNotInvolutive {
        idx: usize,
    },
    PartnerSelfLoop {
        idx: usize,
    },
    AtomPolarityMismatch {
        idx: usize,
        target: usize,
    },
    TooManyParGatesForExhaustiveCheck {
        par_gates: usize,
    },
    SwitchingCycle {
        switching_mask: u64,
    },
    SwitchingDisconnected {
        switching_mask: u64,
        components: usize,
    },
}

/// Cut-free MLL / MLL_MIX proof-net represented by its conclusion formulas and an
/// involutive atomic-link pairing over its flattened literal leaves `0..total_leaves`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct ProofNet {
    pub conclusions: Vec<Formula>,
    pub partner: Vec<usize>,
}

impl ProofNet {
    /// Canonical η-expanded identity proof-net `Π_η(ψ)` proving `⊢ ψ, ψ⊥`.
    pub fn eta_identity(psi: &Formula) -> Self {
        let ell = psi.leaves();
        let mut partner = Vec::with_capacity(2 * ell);
        for k in 0..ell {
            partner.push(ell + k);
        }
        for k in 0..ell {
            partner.push(k);
        }
        Self {
            conclusions: vec![psi.clone(), psi.dual()],
            partner,
        }
    }

    /// True iff `self` is a 2-conclusion η-identity `⊢ ψ, ψ⊥` (in either conclusion order).
    pub fn is_eta_identity(&self) -> bool {
        if self.conclusions.len() != 2 {
            return false;
        }
        let c0 = &self.conclusions[0];
        let c1 = &self.conclusions[1];
        if *c1 != c0.dual() {
            return false;
        }
        let ell = c0.leaves();
        if self.partner.len() != 2 * ell {
            return false;
        }
        (0..ell).all(|k| self.partner[k] == ell + k && self.partner[ell + k] == k)
    }

    /// Canonicalize `self` modulo sequent conclusion permutation (the one-sided MLL
    /// exchange rule): sorts conclusions by `Formula` and, within any block of
    /// identical formulas (up to 6), chooses the permutation minimizing `partner`.
    pub fn canonicalize(&self) -> Self {
        let n_concl = self.conclusions.len();
        if n_concl <= 1 {
            return self.clone();
        }
        let offs = self.conclusion_leaf_offsets();
        let mut order: Vec<usize> = (0..n_concl).collect();
        order.sort_by(|&a, &b| self.conclusions[a].cmp(&self.conclusions[b]));

        let build_for_order = |ord: &[usize]| -> Self {
            let total_leaves = self.partner.len();
            let mut old_to_new = vec![0usize; total_leaves];
            let mut new_concls = Vec::with_capacity(n_concl);
            let mut cursor = 0usize;
            for &ci in ord {
                new_concls.push(self.conclusions[ci].clone());
                let base = offs[ci];
                let len = self.conclusions[ci].leaves();
                for k in 0..len {
                    old_to_new[base + k] = cursor + k;
                }
                cursor += len;
            }
            let mut new_partner = vec![0usize; total_leaves];
            for old_i in 0..total_leaves {
                new_partner[old_to_new[old_i]] = old_to_new[self.partner[old_i]];
            }
            Self {
                conclusions: new_concls,
                partner: new_partner,
            }
        };

        // Fast path when all conclusion formulas in `self` are pairwise distinct:
        let has_ties =
            (1..n_concl).any(|i| self.conclusions[order[i - 1]] == self.conclusions[order[i]]);
        if !has_ties || n_concl > 7 {
            return build_for_order(&order);
        }

        // Refine equal-formula runs (each of small length) by minimizing `partner`.
        let mut best = build_for_order(&order);
        fn permute_blocks(
            idx: usize,
            runs: &[(usize, usize)],
            cur_ord: &mut [usize],
            build: &dyn Fn(&[usize]) -> ProofNet,
            best: &mut ProofNet,
        ) {
            if idx == runs.len() {
                let cand = build(cur_ord);
                if cand.partner < best.partner {
                    *best = cand;
                }
                return;
            }
            let (start, end) = runs[idx];
            fn heap_perm(
                k: usize,
                slice_start: usize,
                runs_idx: usize,
                runs: &[(usize, usize)],
                cur_ord: &mut [usize],
                build: &dyn Fn(&[usize]) -> ProofNet,
                best: &mut ProofNet,
            ) {
                if k <= 1 {
                    permute_blocks(runs_idx + 1, runs, cur_ord, build, best);
                    return;
                }
                heap_perm(k - 1, slice_start, runs_idx, runs, cur_ord, build, best);
                for i in 0..(k - 1) {
                    if k.is_multiple_of(2) {
                        cur_ord.swap(slice_start + i, slice_start + k - 1);
                    } else {
                        cur_ord.swap(slice_start, slice_start + k - 1);
                    }
                    heap_perm(k - 1, slice_start, runs_idx, runs, cur_ord, build, best);
                }
            }
            heap_perm(end - start, start, idx, runs, cur_ord, build, best);
        }

        let mut runs = Vec::new();
        let mut s = 0usize;
        while s < n_concl {
            let mut e = s + 1;
            while e < n_concl && self.conclusions[order[e]] == self.conclusions[order[s]] {
                e += 1;
            }
            if e - s > 1 {
                runs.push((s, e));
            }
            s = e;
        }
        permute_blocks(0, &runs, &mut order, &build_for_order, &mut best);
        best
    }

    pub fn ax_links(&self) -> usize {
        self.partner.len() / 2
    }

    pub fn gate_counts(&self) -> (usize, usize) {
        let mut t = 0;
        let mut p = 0;
        for c in &self.conclusions {
            let (ct, cp) = c.gate_counts();
            t += ct;
            p += cp;
        }
        (t, p)
    }

    /// Structural size `S = L_ax + G_⊗ + G_⅋`.
    pub fn structural_size(&self) -> usize {
        let (t, p) = self.gate_counts();
        self.ax_links() + t + p
    }

    /// Starting leaf offset of each conclusion in `self.conclusions`.
    pub fn conclusion_leaf_offsets(&self) -> Vec<usize> {
        let mut offs = Vec::with_capacity(self.conclusions.len());
        let mut cur = 0;
        for c in &self.conclusions {
            offs.push(cur);
            cur += c.leaves();
        }
        offs
    }

    /// Verify structural well-formedness and the Danos–Regnier switching criterion.
    /// When `allow_mix` is `false` (pure `MLL⁻`), every switching must be connected
    /// and acyclic; when `allow_mix` is `true` (`MLL_MIX`), every switching must be
    /// acyclic (a forest).
    pub fn verify_danos_regnier(&self, allow_mix: bool) -> Result<(), DrError> {
        let mut leaves = Vec::new();
        for c in &self.conclusions {
            c.collect_leaves(&mut leaves);
        }
        let n_leaves = leaves.len();
        if self.partner.len() != n_leaves {
            return Err(DrError::PartnerLengthMismatch {
                expected: n_leaves,
                got: self.partner.len(),
            });
        }
        for i in 0..n_leaves {
            let j = self.partner[i];
            if j >= n_leaves {
                return Err(DrError::PartnerOutOfBounds { idx: i, target: j });
            }
            if j == i {
                return Err(DrError::PartnerSelfLoop { idx: i });
            }
            if self.partner[j] != i {
                return Err(DrError::PartnerNotInvolutive { idx: i });
            }
            let (ai, si) = leaves[i];
            let (aj, sj) = leaves[j];
            if ai != aj || si == sj {
                return Err(DrError::AtomPolarityMismatch { idx: i, target: j });
            }
        }

        // Build explicit graph nodes for formula trees:
        // Nodes `0..n_leaves` are the literal leaves; nodes `n_leaves..total_nodes` are
        // internal `⊗` / `⅋` gates.
        #[derive(Clone, Copy)]
        enum GateNode {
            Tensor(usize, usize),
            Par(usize, usize, usize), // (left, right, par_idx)
        }
        fn build_tree(
            f: &Formula,
            leaf_cursor: &mut usize,
            total_nodes: &mut usize,
            par_count: &mut usize,
            gates: &mut Vec<(usize, GateNode)>,
        ) -> usize {
            match f {
                Formula::Pos(_) | Formula::Neg(_) => {
                    let id = *leaf_cursor;
                    *leaf_cursor += 1;
                    id
                }
                Formula::Tensor(p, q) => {
                    let l = build_tree(p, leaf_cursor, total_nodes, par_count, gates);
                    let r = build_tree(q, leaf_cursor, total_nodes, par_count, gates);
                    let id = *total_nodes;
                    *total_nodes += 1;
                    gates.push((id, GateNode::Tensor(l, r)));
                    id
                }
                Formula::Par(p, q) => {
                    let l = build_tree(p, leaf_cursor, total_nodes, par_count, gates);
                    let r = build_tree(q, leaf_cursor, total_nodes, par_count, gates);
                    let id = *total_nodes;
                    let pidx = *par_count;
                    *total_nodes += 1;
                    *par_count += 1;
                    gates.push((id, GateNode::Par(l, r, pidx)));
                    id
                }
            }
        }

        let mut leaf_cursor = 0;
        let mut total_nodes = n_leaves;
        let mut par_count = 0;
        let mut gates = Vec::new();
        for c in &self.conclusions {
            build_tree(
                c,
                &mut leaf_cursor,
                &mut total_nodes,
                &mut par_count,
                &mut gates,
            );
        }
        if par_count >= 24 {
            return Err(DrError::TooManyParGatesForExhaustiveCheck {
                par_gates: par_count,
            });
        }
        if total_nodes == 0 {
            return Ok(());
        }

        let num_switchings = 1u64 << par_count;
        let mut parent = vec![0usize; total_nodes];
        for mask in 0..num_switchings {
            for (idx, slot) in parent.iter_mut().enumerate() {
                *slot = idx;
            }
            let mut components = total_nodes;
            let mut union = |u: usize, v: usize, comps: &mut usize| -> bool {
                let mut ru = u;
                while parent[ru] != ru {
                    parent[ru] = parent[parent[ru]];
                    ru = parent[ru];
                }
                let mut rv = v;
                while parent[rv] != rv {
                    parent[rv] = parent[parent[rv]];
                    rv = parent[rv];
                }
                if ru == rv {
                    false
                } else {
                    parent[ru] = rv;
                    *comps -= 1;
                    true
                }
            };

            // Add undirected axiom edges `i < partner[i]`.
            for i in 0..n_leaves {
                let j = self.partner[i];
                if i < j && !union(i, j, &mut components) {
                    return Err(DrError::SwitchingCycle {
                        switching_mask: mask,
                    });
                }
            }
            // Add gate edges according to switching `mask`.
            for &(gid, g) in &gates {
                match g {
                    GateNode::Tensor(l, r) => {
                        if !union(gid, l, &mut components) || !union(gid, r, &mut components) {
                            return Err(DrError::SwitchingCycle {
                                switching_mask: mask,
                            });
                        }
                    }
                    GateNode::Par(l, r, pidx) => {
                        let chosen = if ((mask >> pidx) & 1) == 0 { l } else { r };
                        if !union(gid, chosen, &mut components) {
                            return Err(DrError::SwitchingCycle {
                                switching_mask: mask,
                            });
                        }
                    }
                }
            }
            if !allow_mix && components != 1 {
                return Err(DrError::SwitchingDisconnected {
                    switching_mask: mask,
                    components,
                });
            }
        }
        Ok(())
    }

    /// Split a (possibly disconnected) cut-free proof-structure into its connected
    /// component molecules, optionally also cleaving any single-conclusion root `⊗`
    /// (`⊢ C ⊗ D -> ⊢ C + ⊢ D`) by Girard's Splitting Theorem.
    pub fn extract_molecules(&self, cleave_root_tensor: bool) -> Vec<ProofNet> {
        let n_concl = self.conclusions.len();
        if n_concl == 0 {
            return Vec::new();
        }
        let offs = self.conclusion_leaf_offsets();
        let total_leaves = self.partner.len();
        let mut leaf_to_concl = vec![0usize; total_leaves];
        for (ci, c) in self.conclusions.iter().enumerate() {
            let start = offs[ci];
            for k in 0..c.leaves() {
                leaf_to_concl[start + k] = ci;
            }
        }

        // Connected components among conclusion indices via axiom wires.
        let mut visited_concl = vec![false; n_concl];
        let mut raw_components = Vec::new();
        for start_c in 0..n_concl {
            if visited_concl[start_c] {
                continue;
            }
            let mut comp_concls = Vec::new();
            let mut q = VecDeque::new();
            visited_concl[start_c] = true;
            q.push_back(start_c);
            while let Some(ci) = q.pop_front() {
                comp_concls.push(ci);
                let base = offs[ci];
                let len = self.conclusions[ci].leaves();
                for p in base..(base + len) {
                    let partner_concl = leaf_to_concl[self.partner[p]];
                    if !visited_concl[partner_concl] {
                        visited_concl[partner_concl] = true;
                        q.push_back(partner_concl);
                    }
                }
            }
            comp_concls.sort_unstable();

            // Remap leaf indices onto `comp_concls`.
            let mut old_to_new = vec![usize::MAX; total_leaves];
            let mut new_concls = Vec::with_capacity(comp_concls.len());
            let mut cursor = 0usize;
            for &ci in &comp_concls {
                new_concls.push(self.conclusions[ci].clone());
                let base = offs[ci];
                let len = self.conclusions[ci].leaves();
                for k in 0..len {
                    old_to_new[base + k] = cursor + k;
                }
                cursor += len;
            }
            let mut new_partner = vec![0usize; cursor];
            for &ci in &comp_concls {
                let base = offs[ci];
                let len = self.conclusions[ci].leaves();
                for k in 0..len {
                    let old_idx = base + k;
                    new_partner[old_to_new[old_idx]] = old_to_new[self.partner[old_idx]];
                }
            }
            raw_components.push(ProofNet {
                conclusions: new_concls,
                partner: new_partner,
            });
        }

        if !cleave_root_tensor {
            return raw_components;
        }

        // Recursively cleave any single-conclusion `⊢ P ⊗ Q` whose left and right
        // subtrees have no cross-links (always true for valid cut-free MLL proof-nets!).
        let mut out = Vec::new();
        let mut work = VecDeque::from(raw_components);
        while let Some(mol) = work.pop_front() {
            if mol.conclusions.len() == 1
                && let Formula::Tensor(left, right) = &mol.conclusions[0]
            {
                let l_leaves = left.leaves();
                if (0..l_leaves).all(|i| mol.partner[i] < l_leaves) {
                    let left_mol = ProofNet {
                        conclusions: vec![(**left).clone()],
                        partner: mol.partner[..l_leaves].to_vec(),
                    };
                    let right_mol = ProofNet {
                        conclusions: vec![(**right).clone()],
                        partner: mol.partner[l_leaves..]
                            .iter()
                            .map(|&q| q - l_leaves)
                            .collect(),
                    };
                    work.push_back(left_mol);
                    work.push_back(right_mol);
                    continue;
                }
            }
            out.push(mol);
        }
        out
    }
}

/// Result of a binary MLL proof-net collision.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MllReactionOutcome {
    pub products: Vec<ProofNet>,
    /// Number of 0-port closed axiom loops annihilated during cut-elimination.
    pub closed_loops_discarded: usize,
    /// Number of local cut-elimination steps (`⊗/⅋` annihilations + literal splices).
    pub steps: usize,
}

/// **Rule A (Orthodox MLL / MLL_MIX Cut-Elimination):**
/// Cut `m1.conclusions[idx1]` (`ψ`) against `m2.conclusions[idx2]` (`ψ⊥`), trace all
/// alternating paths across the cut-leaves `0..ℓ(ψ)` (handling arbitrary internal
/// self-links inside `ψ` or `ψ⊥` as well as external links!), and return the resulting
/// connected component molecules.
pub fn react_orthodox_cut(
    m1: &ProofNet,
    idx1: usize,
    m2: &ProofNet,
    idx2: usize,
    cleave_root_tensor: bool,
) -> Option<MllReactionOutcome> {
    if idx1 >= m1.conclusions.len() || idx2 >= m2.conclusions.len() {
        return None;
    }
    let psi = &m1.conclusions[idx1];
    let chi = &m2.conclusions[idx2];
    if *chi != psi.dual() {
        return None;
    }

    let ell = psi.leaves();
    let (tg, pg) = psi.gate_counts();
    let steps = ell + tg + pg;

    let offs1 = m1.conclusion_leaf_offsets();
    let offs2 = m2.conclusion_leaf_offsets();
    let n1 = m1.partner.len();
    let n2 = m2.partner.len();
    let cut1_start = offs1[idx1];
    let cut2_start = offs2[idx2];

    // Combined leaf space `0 .. n1 + n2`:
    // `m1` leaves live at `0 .. n1`; `m2` leaves live at `n1 .. n1 + n2`.
    // Cut-bridges pair `cut1_start + k` with `n1 + cut2_start + k` for `k in 0..ell`.
    let total = n1 + n2;
    let mut comb_partner = vec![0usize; total];
    for i in 0..n1 {
        comb_partner[i] = m1.partner[i];
    }
    for j in 0..n2 {
        comb_partner[n1 + j] = n1 + m2.partner[j];
    }
    let is_cut_leaf = |u: usize| -> Option<usize> {
        if u >= cut1_start && u < cut1_start + ell {
            Some(n1 + cut2_start + (u - cut1_start))
        } else if u >= n1 + cut2_start && u < n1 + cut2_start + ell {
            Some(cut1_start + (u - (n1 + cut2_start)))
        } else {
            None
        }
    };

    // Map surviving external leaves to `0 .. rem_leaves`.
    let mut surviving_old = Vec::with_capacity(total - 2 * ell);
    let mut old_to_surv = vec![usize::MAX; total];
    let mut surviving_concls = Vec::with_capacity(m1.conclusions.len() + m2.conclusions.len() - 2);

    for (ci, c) in m1.conclusions.iter().enumerate() {
        if ci == idx1 {
            continue;
        }
        surviving_concls.push(c.clone());
        let base = offs1[ci];
        for k in 0..c.leaves() {
            old_to_surv[base + k] = surviving_old.len();
            surviving_old.push(base + k);
        }
    }
    for (cj, c) in m2.conclusions.iter().enumerate() {
        if cj == idx2 {
            continue;
        }
        surviving_concls.push(c.clone());
        let base = offs2[cj];
        for k in 0..c.leaves() {
            let old = n1 + base + k;
            old_to_surv[old] = surviving_old.len();
            surviving_old.push(old);
        }
    }

    // Follow alternating `(comb_partner, cut_bridge)` paths from each surviving leaf.
    let mut surv_partner = vec![0usize; surviving_old.len()];
    let mut cut_visited = vec![false; 2 * ell];
    let mark_cut = |u: usize, vis: &mut [bool]| {
        if u >= cut1_start && u < cut1_start + ell {
            vis[u - cut1_start] = true;
        } else if u >= n1 + cut2_start && u < n1 + cut2_start + ell {
            vis[ell + (u - (n1 + cut2_start))] = true;
        }
    };

    for (s_idx, &u0) in surviving_old.iter().enumerate() {
        let mut cur = comb_partner[u0];
        while let Some(across) = is_cut_leaf(cur) {
            mark_cut(cur, &mut cut_visited);
            mark_cut(across, &mut cut_visited);
            cur = comb_partner[across];
        }
        surv_partner[s_idx] = old_to_surv[cur];
    }

    // Count any closed loops purely among cut-leaves (`0`-port cycles).
    let mut closed_loops = 0usize;
    for k in 0..ell {
        if !cut_visited[k] {
            closed_loops += 1;
            let start = cut1_start + k;
            let mut cur = start;
            loop {
                mark_cut(cur, &mut cut_visited);
                let p = comb_partner[cur];
                mark_cut(p, &mut cut_visited);
                let across = is_cut_leaf(p).expect("closed cut loop stays in cut leaves");
                cur = across;
                if cur == start {
                    break;
                }
            }
        }
    }

    let raw = ProofNet {
        conclusions: surviving_concls,
        partner: surv_partner,
    };
    Some(MllReactionOutcome {
        products: raw.extract_molecules(cleave_root_tensor),
        closed_loops_discarded: closed_loops,
        steps,
    })
}

/// **Rule B (Fontana's Figure 7 Esterification / Garbage-Retaining Rule):**
/// Performs orthodox path-composed splicing on surviving external leaves `Γ, Δ` AND
/// retains the detached cut-formula trees `ψ` and `ψ⊥` re-linked to each other as the
/// canonical η-identity `Π_η(ψ)` (`⊢ ψ, ψ⊥`).
///
/// By Danos–Regnier switching acyclicity, valid `MLL⁻` / `MLL_MIX` proof-nets never
/// form a closed 0-port alternating loop across `ψ ⋈ ψ⊥` (`closed_loops_discarded == 0`),
/// so this rule strictly conserves `L_ax(X)`, `G_⊗`, `G_⅋`, and the conclusion multiset
/// even when `ψ` or `ψ⊥` contains internal axiom links.
pub fn react_fontana_fig7(
    m1: &ProofNet,
    idx1: usize,
    m2: &ProofNet,
    idx2: usize,
) -> Option<Vec<ProofNet>> {
    if idx1 >= m1.conclusions.len() || idx2 >= m2.conclusions.len() {
        return None;
    }
    let psi = &m1.conclusions[idx1];
    let chi = &m2.conclusions[idx2];
    if *chi != psi.dual() {
        return None;
    }
    let outcome = react_orthodox_cut(m1, idx1, m2, idx2, false)?;
    if outcome.closed_loops_discarded != 0 {
        return None;
    }
    let mut out = outcome.products;
    out.push(ProofNet::eta_identity(psi));
    Some(out)
}

/// Construct Fontana's exact Figure 7 reactants `(Π₁, Π₂)` and formulas `(α, β, γ, δ)`
/// over atoms `A=0, B=1, C=2, D=3` (IIASA WP-96-027, p. 36 & p. 83).
pub fn fontana_figure7_fixtures() -> (ProofNet, ProofNet, Formula, Formula, Formula, Formula) {
    let a = 0u16;
    let b = 1u16;
    let c = 2u16;
    let d = 3u16;

    // β = (A ⊗ B⊥) ⊗ C
    let beta = Formula::tensor(
        Formula::tensor(Formula::pos(a), Formula::neg(b)),
        Formula::pos(c),
    );
    // α = (A⊥ ⅋ B) ⅋ (C⊥ ⊗ D)
    let alpha = Formula::par(
        Formula::par(Formula::neg(a), Formula::pos(b)),
        Formula::tensor(Formula::neg(c), Formula::pos(d)),
    );
    // γ = D⊥
    let gamma = Formula::neg(d);
    // δ = A ⊗ (B⊥ ⊗ C)
    let delta = Formula::tensor(
        Formula::pos(a),
        Formula::tensor(Formula::neg(b), Formula::pos(c)),
    );

    // Π₁: conclusions `[α, β, γ]` (as ordered on p. 36: `α` has 4 leaves 0..4,
    // `β` has 3 leaves 4..7, `γ` has 1 leaf 7).
    // Leaves: 0:A⊥_α, 1:B_α, 2:C⊥_α, 3:D_α | 4:A_β, 5:B⊥_β, 6:C_β | 7:D⊥_γ.
    let pi1 = ProofNet {
        conclusions: vec![alpha.clone(), beta.clone(), gamma.clone()],
        partner: vec![4, 5, 6, 7, 0, 1, 2, 3],
    };

    // Π₂: conclusions `[β⊥, δ]` (`β⊥` has 3 leaves 0..3, `δ` has 3 leaves 3..6).
    let pi2 = ProofNet {
        conclusions: vec![beta.dual(), delta.clone()],
        partner: vec![3, 4, 5, 0, 1, 2],
    };

    (pi1, pi2, alpha, beta, gamma, delta)
}
