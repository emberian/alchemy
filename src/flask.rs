//! Stochastic mass-action reactors for conserved-bath interaction combinators and
//! Fontana's MC2 proof-net chemistry, together with small-package enumeration and
//! algebraic closure / self-maintenance analysis.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt;

use crate::inet::{
    AbortReason, Bath, CellKind, Package, Port, ReduceConfig, ScratchArena, ScratchBuilder,
};
use crate::mll::{ProofNet, react_fontana_fig7, react_orthodox_cut};

/// Deterministic SplitMix64 generator (zero external dependencies).
#[derive(Clone, Debug)]
pub struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    pub const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    #[inline]
    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    #[inline]
    pub fn next_usize(&mut self, bound: usize) -> usize {
        assert!(bound > 0);
        (self.next_u64() % (bound as u64)) as usize
    }

    /// Sample two distinct indices `(i, j)` uniformly from `0..n` (`n >= 2`).
    #[inline]
    pub fn sample_distinct_pair(&mut self, n: usize) -> (usize, usize) {
        assert!(n >= 2);
        let i = self.next_usize(n);
        let r = self.next_usize(n - 1);
        let j = if r >= i { r + 1 } else { r };
        (i, j)
    }
}

/// Interned species identifier inside a [`CombinatorFlask`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct SpeciesId(pub u32);

impl fmt::Display for SpeciesId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "S{}", self.0)
    }
}

/// Metadata for a canonical 1-root `Package` species.
#[derive(Clone, Debug)]
pub struct SpeciesRecord {
    pub id: SpeciesId,
    pub pkg: Package,
    pub cells: Bath,
    pub live_count: usize,
    pub total_synthesized: u64,
    pub label: Option<String>,
}

impl SpeciesRecord {
    pub fn display_name(&self) -> String {
        match &self.label {
            Some(lbl) => format!("{}({})", lbl, self.id),
            None => format!("{}{}", self.id, self.cells),
        }
    }
}

/// Recorded transition for an ordered reactant pair `(op, arg)`.
#[derive(Clone, Debug)]
pub struct ReactionEdge {
    pub products: Vec<SpeciesId>,
    pub steps: usize,
    pub peak_borrowed: Bath,
    pub commits: u64,
}

/// Summary of organizational closure and self-maintenance for a species subset `S`.
#[derive(Clone, Debug)]
pub struct OrganisationReport {
    pub candidate_species: Vec<SpeciesId>,
    /// Species outside `S` synthesized by collisions within `S x S`.
    pub leaked_products: Vec<SpeciesId>,
    /// Species in `S` produced by at least one collision within `S x S`.
    pub produced_in_set: BTreeSet<SpeciesId>,
    /// Species in `S` NEVER produced by any collision within `S x S`.
    pub unproduced_in_set: Vec<SpeciesId>,
    /// `leaked_products.is_empty()` (`S ∘ S ⊆ S`).
    pub is_algebraically_closed: bool,
    /// `unproduced_in_set.is_empty()` (`S ⊆ S ∘ S`).
    pub is_self_maintaining: bool,
}

/// Well-mixed stochastic mass-action reactor over conserved-bath combinator packages.
pub struct CombinatorFlask {
    pub molecules: Vec<SpeciesId>,
    pub species: Vec<SpeciesRecord>,
    intern_map: HashMap<Package, SpeciesId>,
    pub bath: Bath,
    pub initial_mass: Bath,
    pub cfg: ReduceConfig,
    pub rng: SplitMix64,
    arena: ScratchArena,
    pub reactions: BTreeMap<(SpeciesId, SpeciesId), ReactionEdge>,

    // Telemetry counters:
    pub total_collisions: u64,
    pub committed_collisions: u64,
    pub aborts_bath: [u64; 4],
    pub aborts_irreducible: u64,
    pub aborts_step_limit: u64,
    pub aborts_unreduced: u64,
    pub total_cleavages: u64,
}

impl CombinatorFlask {
    pub fn new(bath: Bath, cfg: ReduceConfig, seed: u64) -> Self {
        Self {
            molecules: Vec::new(),
            species: Vec::new(),
            intern_map: HashMap::new(),
            bath,
            initial_mass: bath,
            cfg,
            rng: SplitMix64::new(seed),
            arena: ScratchArena::with_capacity(256),
            reactions: BTreeMap::new(),
            total_collisions: 0,
            committed_collisions: 0,
            aborts_bath: [0; 4],
            aborts_irreducible: 0,
            aborts_step_limit: 0,
            aborts_unreduced: 0,
            total_cleavages: 0,
        }
    }

    /// Intern a reduced `Package` without adding copies to the soup.
    pub fn intern_species(&mut self, pkg: Package, label: Option<&str>) -> SpeciesId {
        if let Some(&id) = self.intern_map.get(&pkg) {
            if let Some(lbl) = label
                && self.species[id.0 as usize].label.is_none()
            {
                self.species[id.0 as usize].label = Some(lbl.to_string());
            }
            return id;
        }
        pkg.verify_reduced()
            .expect("all interned flask species must be reduced packages");
        let id = SpeciesId(self.species.len() as u32);
        let cells = pkg.cell_counts();
        self.intern_map.insert(pkg.clone(), id);
        self.species.push(SpeciesRecord {
            id,
            pkg,
            cells,
            live_count: 0,
            total_synthesized: 0,
            label: label.map(str::to_string),
        });
        id
    }

    /// Seed `copies` molecules of `pkg` into the flask, updating `initial_mass` accordingly.
    pub fn seed(&mut self, pkg: Package, copies: usize, label: Option<&str>) -> SpeciesId {
        let id = self.intern_species(pkg, label);
        if copies > 0 {
            let cells = self.species[id.0 as usize].cells;
            for k in 0..4 {
                self.initial_mass.0[k] += cells.0[k] * (copies as u64);
            }
            self.species[id.0 as usize].live_count += copies;
            self.molecules.extend(std::iter::repeat_n(id, copies));
        }
        self.assert_mass_conserved();
        id
    }

    /// Compute current 4-species mass `bath + sum_{m in molecules} cells(m)`.
    pub fn current_total_mass(&self) -> Bath {
        let mut total = self.bath;
        for rec in &self.species {
            if rec.live_count > 0 {
                let c = rec.live_count as u64;
                for k in 0..4 {
                    total.0[k] += rec.cells.0[k] * c;
                }
            }
        }
        total
    }

    /// Verify exact 4-component mass conservation and live-count consistency.
    pub fn assert_mass_conserved(&self) {
        assert_eq!(
            self.current_total_mass(),
            self.initial_mass,
            "4-vector mass conservation violated in CombinatorFlask"
        );
    }

    /// Collide two specific molecule slots `idx_op != idx_arg` in `self.molecules`.
    /// On commit, consumes both reactants and pushes all cleaved product packages.
    /// On abort, leaves `self.molecules` and `self.bath` strictly unchanged.
    pub fn collide_slots(
        &mut self,
        idx_op: usize,
        idx_arg: usize,
    ) -> Result<Vec<SpeciesId>, AbortReason> {
        assert_ne!(
            idx_op, idx_arg,
            "cannot collide a molecule slot with itself"
        );
        assert!(idx_op < self.molecules.len() && idx_arg < self.molecules.len());
        self.total_collisions += 1;

        let sp_op = self.molecules[idx_op];
        let sp_arg = self.molecules[idx_arg];
        let pkg_op = self.species[sp_op.0 as usize].pkg.clone();
        let pkg_arg = self.species[sp_arg.0 as usize].pkg.clone();

        match self
            .arena
            .collide_packages(&pkg_op, &pkg_arg, &mut self.bath, self.cfg)
        {
            Ok(outcome) => {
                self.committed_collisions += 1;
                if outcome.products.len() > 1 {
                    self.total_cleavages += (outcome.products.len() - 1) as u64;
                }

                // Remove the two consumed slots in descending index order so swap_remove
                // never invalidates the smaller index!
                let (hi, lo) = if idx_op > idx_arg {
                    (idx_op, idx_arg)
                } else {
                    (idx_arg, idx_op)
                };
                self.molecules.swap_remove(hi);
                self.molecules.swap_remove(lo);
                self.species[sp_op.0 as usize].live_count -= 1;
                self.species[sp_arg.0 as usize].live_count -= 1;

                let mut prod_ids = Vec::with_capacity(outcome.products.len());
                for prod_pkg in outcome.products {
                    let pid = self.intern_species(prod_pkg, None);
                    self.species[pid.0 as usize].live_count += 1;
                    self.species[pid.0 as usize].total_synthesized += 1;
                    self.molecules.push(pid);
                    prod_ids.push(pid);
                }

                let edge = self
                    .reactions
                    .entry((sp_op, sp_arg))
                    .or_insert_with(|| ReactionEdge {
                        products: prod_ids.clone(),
                        steps: outcome.steps,
                        peak_borrowed: outcome.peak_borrowed,
                        commits: 0,
                    });
                edge.commits += 1;

                debug_assert_eq!(self.current_total_mass(), self.initial_mass);
                Ok(prod_ids)
            }
            Err(reason) => {
                match reason {
                    AbortReason::BathExhausted(k) => self.aborts_bath[k] += 1,
                    AbortReason::IrreducibleCut => self.aborts_irreducible += 1,
                    AbortReason::StepLimitExceeded => self.aborts_step_limit += 1,
                    AbortReason::UnreducedOrDisconnectedCells | AbortReason::DegenerateWire => {
                        self.aborts_unreduced += 1
                    }
                }
                Err(reason)
            }
        }
    }

    /// Collide one uniformly sampled ordered pair `(idx_op, idx_arg)` if `molecules.len() >= 2`.
    pub fn step_random(&mut self) -> Option<Result<Vec<SpeciesId>, AbortReason>> {
        if self.molecules.len() < 2 {
            return None;
        }
        let (i, j) = self.rng.sample_distinct_pair(self.molecules.len());
        Some(self.collide_slots(i, j))
    }

    /// Run `n_collisions` random mass-action collisions and assert mass conservation at exit.
    pub fn run(&mut self, n_collisions: u64) {
        for _ in 0..n_collisions {
            if self.step_random().is_none() {
                break;
            }
        }
        self.assert_mass_conserved();
    }

    /// Return all currently live species sorted by descending abundance `(SpeciesId, count)`.
    pub fn live_census(&self) -> Vec<(SpeciesId, usize)> {
        let mut out: Vec<(SpeciesId, usize)> = self
            .species
            .iter()
            .filter(|r| r.live_count > 0)
            .map(|r| (r.id, r.live_count))
            .collect();
        out.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
        out
    }

    /// **Conserved Perturbation / Self-Repair Test:**
    /// Dissociate every live molecule of `target` back into raw bath monomers
    /// (`bath += count * cells(target)`), strictly preserving `initial_mass`.
    /// Returns the number of molecules dissolved.
    pub fn dissolve_species_to_bath(&mut self, target: SpeciesId) -> usize {
        let count = self.species[target.0 as usize].live_count;
        if count == 0 {
            return 0;
        }
        let cells = self.species[target.0 as usize].cells;
        for k in 0..4 {
            self.bath.0[k] += cells.0[k] * (count as u64);
        }
        self.species[target.0 as usize].live_count = 0;
        self.molecules.retain(|&sp| sp != target);
        self.assert_mass_conserved();
        count
    }

    /// Evaluate exact pairwise algebraic closure (`S ∘ S ⊆ S`) and self-maintenance
    /// (`S ⊆ S ∘ S`) of a candidate species subset `candidates` against `probe_bath`.
    pub fn analyze_organisation(
        &mut self,
        candidates: &[SpeciesId],
        probe_bath: Bath,
    ) -> OrganisationReport {
        let cand_set: BTreeSet<SpeciesId> = candidates.iter().copied().collect();
        let cand_vec: Vec<SpeciesId> = cand_set.iter().copied().collect();
        let mut leaked = BTreeSet::new();
        let mut produced_in_set = BTreeSet::new();
        let mut scratch = ScratchArena::with_capacity(256);

        for &a in &cand_vec {
            for &b in &cand_vec {
                let pkg_a = self.species[a.0 as usize].pkg.clone();
                let pkg_b = self.species[b.0 as usize].pkg.clone();
                let mut bath_copy = probe_bath;
                if let Ok(outcome) =
                    scratch.collide_packages(&pkg_a, &pkg_b, &mut bath_copy, self.cfg)
                {
                    for prod in outcome.products {
                        let pid = self.intern_species(prod, None);
                        if cand_set.contains(&pid) {
                            produced_in_set.insert(pid);
                        } else {
                            leaked.insert(pid);
                        }
                    }
                }
            }
        }

        let leaked_products: Vec<SpeciesId> = leaked.into_iter().collect();
        let unproduced_in_set: Vec<SpeciesId> = cand_vec
            .iter()
            .copied()
            .filter(|sp| !produced_in_set.contains(sp))
            .collect();
        let is_algebraically_closed = leaked_products.is_empty();
        let is_self_maintaining = unproduced_in_set.is_empty();

        OrganisationReport {
            candidate_species: cand_vec,
            leaked_products,
            produced_in_set,
            unproduced_in_set,
            is_algebraically_closed,
            is_self_maintaining,
        }
    }
}

// ============================================================================
// Fontana's MC2 Proof-Net Vessel (Rule A vs. Rule B)
// ============================================================================

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MllMode {
    /// Rule A: Orthodox MLL / MLL_MIX cut-elimination (`ΔS = -(3ℓ - 2) <= -1`).
    OrthodoxCut { cleave_root_tensor: bool },
    /// Rule B: Fontana's Figure 7 esterification rule (`Π₁ + Π₂ -> cutElim + Π_η(ψ)`).
    FontanaFig7,
}

/// Stochastic vessel of cut-free `ProofNet` molecules for testing Theorems 1 & 2.
pub struct MllVessel {
    pub molecules: Vec<ProofNet>,
    pub mode: MllMode,
    pub rng: SplitMix64,
    pub collisions_attempted: u64,
    pub reactive_collisions: u64,
    /// Collisions that strictly changed the vessel's molecule multiset!
    pub state_changing_collisions: u64,
}

impl MllVessel {
    pub fn new(molecules: Vec<ProofNet>, mode: MllMode, seed: u64) -> Self {
        Self {
            molecules,
            mode,
            rng: SplitMix64::new(seed),
            collisions_attempted: 0,
            reactive_collisions: 0,
            state_changing_collisions: 0,
        }
    }

    pub fn total_structural_size(&self) -> usize {
        self.molecules.iter().map(ProofNet::structural_size).sum()
    }

    pub fn total_open_conclusions(&self) -> usize {
        self.molecules.iter().map(|m| m.conclusions.len()).sum()
    }

    pub fn gate_asymmetry(&self) -> isize {
        self.molecules
            .iter()
            .map(|m| {
                let (t, p) = m.gate_counts();
                (t as isize) - (p as isize)
            })
            .sum()
    }

    pub fn eta_water_count(&self) -> usize {
        self.molecules
            .iter()
            .filter(|m| m.is_eta_identity())
            .count()
    }

    /// True iff ANY ordered pair `(m1, idx1, m2, idx2)` (`m1 != m2`) can still react.
    pub fn has_any_reactive_pair(&self) -> bool {
        for i in 0..self.molecules.len() {
            for j in (i + 1)..self.molecules.len() {
                for c1 in &self.molecules[i].conclusions {
                    let dual = c1.dual();
                    if self.molecules[j].conclusions.contains(&dual) {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// Attempt one uniformly random collision `(m1, idx1)` vs `(m2, idx2)`.
    pub fn step_random(&mut self) -> bool {
        if self.molecules.len() < 2 {
            return false;
        }
        self.collisions_attempted += 1;
        let (i, j) = self.rng.sample_distinct_pair(self.molecules.len());
        if self.molecules[i].conclusions.is_empty() || self.molecules[j].conclusions.is_empty() {
            return false;
        }
        let idx1 = self.rng.next_usize(self.molecules[i].conclusions.len());
        let idx2 = self.rng.next_usize(self.molecules[j].conclusions.len());

        let m1 = self.molecules[i].clone();
        let m2 = self.molecules[j].clone();

        let prods_opt = match self.mode {
            MllMode::OrthodoxCut { cleave_root_tensor } => {
                react_orthodox_cut(&m1, idx1, &m2, idx2, cleave_root_tensor).map(|o| o.products)
            }
            MllMode::FontanaFig7 => react_fontana_fig7(&m1, idx1, &m2, idx2),
        };

        let Some(products) = prods_opt else {
            return false;
        };
        self.reactive_collisions += 1;

        // Check whether `{products}` equals `{m1, m2}` as a multiset modulo sequent exchange!
        let m1_c = m1.canonicalize();
        let m2_c = m2.canonicalize();
        let unchanged = if products.len() == 2 {
            let p0_c = products[0].canonicalize();
            let p1_c = products[1].canonicalize();
            (p0_c == m1_c && p1_c == m2_c) || (p0_c == m2_c && p1_c == m1_c)
        } else {
            false
        };
        if !unchanged {
            self.state_changing_collisions += 1;
        }

        let (hi, lo) = if i > j { (i, j) } else { (j, i) };
        self.molecules.swap_remove(hi);
        self.molecules.swap_remove(lo);
        self.molecules.extend(products);
        true
    }
}

// ============================================================================
// Exhaustive Small-Package Enumerator (1..=max_cells)
// ============================================================================

/// Exhaustively enumerate all canonical, reduced, connected 1-root `Package`s with
/// `1..=max_cells` combinator cells over `{Con0, Con1, Dup, Era}`.
///
/// When `exclude_cleavable_con1` is `true`, omits packages whose root is a principal
/// `Con1` cell with two disconnected child components (since `CLEAVE` splits those
/// immediately into two smaller packages).
pub fn enumerate_reduced_packages(max_cells: usize, exclude_cleavable_con1: bool) -> Vec<Package> {
    assert!(
        max_cells <= 5,
        "exhaustive port-matching enumeration is intended for max_cells <= 5"
    );
    let alphabet = [CellKind::Con0, CellKind::Con1, CellKind::Dup, CellKind::Era];
    let mut seen: HashSet<Package> = HashSet::new();
    let mut result: Vec<Package> = Vec::new();

    for n in 1..=max_cells {
        // Non-decreasing `CellKind` multisets suffice because canonicalization is
        // permutation-invariant!
        let mut multiset = vec![0usize; n];
        loop {
            let kinds: Vec<CellKind> = multiset.iter().map(|&idx| alphabet[idx]).collect();
            enumerate_wirings_for_kinds(&kinds, exclude_cleavable_con1, &mut seen, &mut result);

            // Advance non-decreasing index tuple in `0..alphabet.len()`
            let mut pos = n;
            while pos > 0 && multiset[pos - 1] == alphabet.len() - 1 {
                pos -= 1;
            }
            if pos == 0 {
                break;
            }
            let next_val = multiset[pos - 1] + 1;
            for slot in &mut multiset[(pos - 1)..n] {
                *slot = next_val;
            }
        }
    }

    result.sort_by(|a, b| a.size().cmp(&b.size()).then_with(|| a.cmp(b)));
    result
}

fn enumerate_wirings_for_kinds(
    kinds: &[CellKind],
    exclude_cleavable_con1: bool,
    seen: &mut HashSet<Package>,
    result: &mut Vec<Package>,
) {
    // Collect all cell ports + 1 virtual RootCap port; total ports must be even!
    let mut ports = Vec::new();
    for (i, &k) in kinds.iter().enumerate() {
        for s in 0..k.port_count() {
            ports.push((i, s));
        }
    }
    let total_cell_ports = ports.len();
    // Adding 1 root wire requires `total_cell_ports + 1` to be even, i.e., `total_cell_ports` odd!
    if total_cell_ports % 2 == 0 {
        return;
    }
    // Index `total_cell_ports` represents `RootCap:0`.
    let m = total_cell_ports + 1;
    let root_idx = total_cell_ports;
    let mut mate = vec![usize::MAX; m];

    fn backtrack(
        mate: &mut [usize],
        ports: &[(usize, usize)],
        kinds: &[CellKind],
        root_idx: usize,
        exclude_cleavable_con1: bool,
        seen: &mut HashSet<Package>,
        result: &mut Vec<Package>,
    ) {
        let Some(first) = mate.iter().position(|&x| x == usize::MAX) else {
            // Build candidate in a ScratchArena and test `extract_canonical_with_count`!
            let mut arena = ScratchArena::with_capacity(kinds.len() + 2);
            let mut ids = Vec::with_capacity(kinds.len());
            let mut sb_ports = Vec::with_capacity(ports.len() + 1);
            // Use `ScratchBuilder` only on valid reduced nets; here we construct directly via
            // `try_build_candidate` so cyclic / disconnected matchings are cleanly skipped.
            if let Some(pkg) = try_build_candidate(
                &mut arena,
                &mut ids,
                &mut sb_ports,
                kinds,
                ports,
                mate,
                exclude_cleavable_con1,
            ) && seen.insert(pkg.clone())
            {
                result.push(pkg);
            }
            return;
        };

        for second in (first + 1)..mate.len() {
            if mate[second] != usize::MAX {
                continue;
            }
            // Prune principal-to-principal cuts immediately (`s == 0 && s2 == 0`)!
            if first < root_idx && second < root_idx {
                let (c1, s1) = ports[first];
                let (c2, s2) = ports[second];
                if s1 == 0 && s2 == 0 {
                    continue;
                }
                // Also prune immediate 1-cell vicious self-loop `c:0 <-> c:aux`!
                if c1 == c2 && (s1 == 0 || s2 == 0) {
                    continue;
                }
            }
            mate[first] = second;
            mate[second] = first;
            backtrack(
                mate,
                ports,
                kinds,
                root_idx,
                exclude_cleavable_con1,
                seen,
                result,
            );
            mate[first] = usize::MAX;
            mate[second] = usize::MAX;
        }
    }

    backtrack(
        &mut mate,
        &ports,
        kinds,
        root_idx,
        exclude_cleavable_con1,
        seen,
        result,
    );
}

fn try_build_candidate(
    _arena: &mut ScratchArena,
    _ids: &mut Vec<u32>,
    _sb_ports: &mut Vec<Port>,
    kinds: &[CellKind],
    ports: &[(usize, usize)],
    mate: &[usize],
    exclude_cleavable_con1: bool,
) -> Option<Package> {
    let n = kinds.len();
    let root_idx = ports.len();
    let cap_port = Port::new(n as u32, 0);

    let mut raw_ports = vec![[Port::NONE; 3]; n];
    let map_idx = |idx: usize| -> Port {
        if idx == root_idx {
            cap_port
        } else {
            let (ci, si) = ports[idx];
            Port::new(ci as u32, si as u8)
        }
    };
    for idx in 0..ports.len() {
        let (ci, si) = ports[idx];
        raw_ports[ci][si] = map_idx(mate[idx]);
    }
    let root_target = map_idx(mate[root_idx]);
    let raw_pkg = Package {
        kinds: kinds.to_vec(),
        ports: raw_ports,
        root_target,
    };
    if raw_pkg.verify_reduced().is_err() {
        return None;
    }

    // Canonicalize via `ScratchBuilder` (which also verifies connectedness of all `n` cells)!
    let canon = ScratchBuilder::build(|b| {
        let ids: Vec<u32> = kinds.iter().map(|&k| b.add_cell(k)).collect();
        for idx in 0..ports.len() {
            let m_idx = mate[idx];
            if m_idx == root_idx {
                continue;
            }
            if idx < m_idx {
                let (c1, s1) = ports[idx];
                let (c2, s2) = ports[m_idx];
                b.link(Port::new(ids[c1], s1 as u8), Port::new(ids[c2], s2 as u8));
            }
        }
        let (rc, rs) = ports[mate[root_idx]];
        Port::new(ids[rc], rs as u8)
    });
    if canon.size() != n {
        // Had a disconnected component not reached from `RootCap`!
        return None;
    }
    if exclude_cleavable_con1
        && canon.root_target.slot() == 0
        && canon.kinds[canon.root_target.node()] == CellKind::Con1
    {
        // Check if removing the root `Con1` disconnects its two children:
        // Test by colliding `I + canon` in a generous bath with `cleave_root_con1 = true`!
        let mut check_arena = ScratchArena::with_capacity(n + 4);
        let mut bath = Bath::new(16, 16, 16, 16);
        let id_pkg = Package::identity();
        if let Ok(out) = check_arena.collide_packages(
            &id_pkg,
            &canon,
            &mut bath,
            ReduceConfig {
                max_steps: 64,
                commute_con0_con1: false,
                cleave_root_con1: true,
            },
        ) && out.products.len() > 1
        {
            return None;
        }
    }
    Some(canon)
}
