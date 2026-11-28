//! Conserved-bath Interaction Combinators (`CON_0`, `CON_1`, `DUP`, `ERA`) and
//! Lafont's §2.6 Genetic-Code (`!π`) + Decoder (`D_n`) machinery.
//!
//! Data structures (see `notes/01-fontana-1995-and-conservation.md` §4):
//! - [`Port`]: packed `u32` `(node_id << 2) | slot` (`slot` in `0..=2`; `u32::MAX` = `NONE`).
//! - [`ScratchArena`]: flat `Vec<CellKind>` + `Vec<[Port; 3]>` + `free_list` + two-bucket
//!   active-pair worklist (`refund_q` for `ANNI`/`VOID`, `spend_q` for `ERAS`/`COMM`).
//! - [`Package`]: compact, immutable 1-root reduced combinator net (`O(m)` canonicalized
//!   so `PartialEq` / `Hash` decide exact graph isomorphism).

use std::collections::VecDeque;
use std::fmt;

/// Packed `(node_id << 2) | slot` port handle.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Port(pub u32);

impl Port {
    pub const NONE: Self = Self(u32::MAX);

    #[inline]
    pub const fn new(node: u32, slot: u8) -> Self {
        debug_assert!(slot < 4);
        Self((node << 2) | (slot as u32))
    }

    #[inline]
    pub const fn node(self) -> usize {
        (self.0 >> 2) as usize
    }

    #[inline]
    pub const fn node_u32(self) -> u32 {
        self.0 >> 2
    }

    #[inline]
    pub const fn slot(self) -> usize {
        (self.0 & 3) as usize
    }

    #[inline]
    pub const fn is_principal(self) -> bool {
        self.0 != u32::MAX && (self.0 & 3) == 0
    }
}

impl fmt::Debug for Port {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if *self == Self::NONE {
            write!(f, "NONE")
        } else {
            write!(f, "n{}:s{}", self.node(), self.slot())
        }
    }
}

/// Cell species in the interaction-combinator arena.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum CellKind {
    Free = 0,
    /// `γ₀`: λ-abstraction / application / `⅋`-receptor (arity 2).
    Con0 = 1,
    /// `γ₁`: tensor pair `⊗` that cleaves at a package root when disconnected (arity 2).
    Con1 = 2,
    /// `δ`: Lafont symmetric duplicator / exponential multiplexer (arity 2).
    Dup = 3,
    /// `ε`: nullary eraser / weakening node (arity 0).
    Era = 4,
    /// Boundary root cap (1 port at slot 0 holding a package's root wire).
    RootCap = 5,
}

impl CellKind {
    #[inline]
    pub const fn arity(self) -> usize {
        match self {
            Self::Con0 | Self::Con1 | Self::Dup => 2,
            Self::Era | Self::RootCap | Self::Free => 0,
        }
    }

    #[inline]
    pub const fn port_count(self) -> usize {
        match self {
            Self::Con0 | Self::Con1 | Self::Dup => 3,
            Self::Era | Self::RootCap => 1,
            Self::Free => 0,
        }
    }

    #[inline]
    pub const fn is_comb(self) -> bool {
        matches!(self, Self::Con0 | Self::Con1 | Self::Dup | Self::Era)
    }

    #[inline]
    pub const fn bath_idx(self) -> Option<usize> {
        match self {
            Self::Con0 => Some(0),
            Self::Con1 => Some(1),
            Self::Dup => Some(2),
            Self::Era => Some(3),
            Self::Free | Self::RootCap => None,
        }
    }

    pub const fn short_name(self) -> &'static str {
        match self {
            Self::Free => "_",
            Self::Con0 => "γ0",
            Self::Con1 => "γ1",
            Self::Dup => "δ",
            Self::Era => "ε",
            Self::RootCap => "R",
        }
    }
}

/// 4-species monomer inventory `[γ₀, γ₁, δ, ε]`.
#[derive(Clone, Copy, PartialEq, Eq, Default, Hash, Debug)]
pub struct Bath(pub [u64; 4]);

impl Bath {
    pub const ZERO: Self = Self([0, 0, 0, 0]);

    pub const fn new(con0: u64, con1: u64, dup: u64, era: u64) -> Self {
        Self([con0, con1, dup, era])
    }

    #[inline]
    pub fn add(self, rhs: Self) -> Self {
        Self([
            self.0[0] + rhs.0[0],
            self.0[1] + rhs.0[1],
            self.0[2] + rhs.0[2],
            self.0[3] + rhs.0[3],
        ])
    }

    #[inline]
    pub fn total_cells(self) -> u64 {
        self.0[0] + self.0[1] + self.0[2] + self.0[3]
    }
}

impl fmt::Display for Bath {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "[γ0:{}, γ1:{}, δ:{}, ε:{}]",
            self.0[0], self.0[1], self.0[2], self.0[3]
        )
    }
}

/// Why a collision aborted transactionally (returning `A + B` elastically).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AbortReason {
    /// Bath ran out of monomer `species_idx` (`0=γ0, 1=γ1, 2=δ, 3=ε`).
    BathExhausted(usize),
    /// Irreducible cut `γ0 ⋈ γ1` when `commute_con0_con1` is disabled.
    IrreducibleCut,
    /// Reduction exceeded `max_steps`.
    StepLimitExceeded,
    /// Disconnected non-empty cycle of cells (vicious circle of length >= 1) or
    /// remaining principal-to-principal cut.
    UnreducedOrDisconnectedCells,
    /// Output collapsed to a pure root-to-root wire (impossible for 1-root packages,
    /// guarded for completeness).
    DegenerateWire,
}

/// Policy controlling interaction rules in the combinator arena.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ReduceConfig {
    pub max_steps: usize,
    /// Whether `γ₀ ⋈ γ₁` commutes (`true`, full Lafont symmetry) or aborts as a
    /// polarity/type mismatch (`false`, strict `λ/⅋` vs `⊗` separation).
    pub commute_con0_con1: bool,
    /// Whether top-level disconnected `γ₁(P₁, P₂)` roots cleave into `P₁ + P₂`
    /// returning `1 γ₁` to the bath.
    pub cleave_root_con1: bool,
}

impl Default for ReduceConfig {
    fn default() -> Self {
        Self {
            max_steps: 4096,
            commute_con0_con1: false,
            cleave_root_con1: true,
        }
    }
}

/// Canonical, isomorphism-invariant 1-root reduced combinator package.
///
/// Cells `0..kinds.len()` are ordered by deterministic root-first pre-order walk;
/// node `kinds.len()` (implicitly) is the `RootCap` at slot `0`.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Package {
    pub kinds: Vec<CellKind>,
    /// `ports[i][s]` holds the opposite `Port` for cell `i`, slot `s`.
    /// `RootCap` sits at virtual node index `kinds.len()`, slot `0`.
    pub ports: Vec<[Port; 3]>,
    /// Port facing the virtual `RootCap` (`Port::new(kinds.len() as u32, 0)`).
    pub root_target: Port,
}

impl Package {
    /// Count `(γ₀, γ₁, δ, ε)` cells in this package.
    pub fn cell_counts(&self) -> Bath {
        let mut c = [0u64; 4];
        for &k in &self.kinds {
            if let Some(idx) = k.bath_idx() {
                c[idx] += 1;
            }
        }
        Bath(c)
    }

    pub fn size(&self) -> usize {
        self.kinds.len()
    }

    pub fn has_dup(&self) -> bool {
        self.kinds.contains(&CellKind::Dup)
    }

    /// Count `(w_pa, w_aa, f_prin, f_aux)` to verify the Port-Cell Identity
    /// `n_γ0 + n_γ1 + n_δ - n_ε = 2 * w_aa + f_aux - f_prin`.
    pub fn wire_stats(&self) -> (usize, usize, usize, usize) {
        let cap_node = self.kinds.len();
        let mut w_pa_twice = 0usize;
        let mut w_aa_twice = 0usize;
        for (i, &k) in self.kinds.iter().enumerate() {
            for s in 0..k.port_count() {
                let q = self.ports[i][s];
                if q.node() == cap_node {
                    continue;
                }
                let p_prin = s == 0;
                let q_prin = q.slot() == 0;
                assert!(
                    !(p_prin && q_prin),
                    "reduced Package must contain zero principal-to-principal cuts"
                );
                if p_prin != q_prin {
                    w_pa_twice += 1;
                } else {
                    w_aa_twice += 1;
                }
            }
        }
        let (f_prin, f_aux) = if self.root_target.slot() == 0 {
            (1, 0)
        } else {
            (0, 1)
        };
        (w_pa_twice / 2, w_aa_twice / 2, f_prin, f_aux)
    }

    /// Check reducedness (involution, connectedness from root, zero cuts, zero vicious circles).
    pub fn verify_reduced(&self) -> Result<(), &'static str> {
        let n = self.kinds.len();
        if n == 0 {
            return Err("empty package");
        }
        let cap = Port::new(n as u32, 0);
        if self.root_target.node() >= n {
            return Err("root_target out of bounds");
        }
        if self.ports[self.root_target.node()][self.root_target.slot()] != cap {
            return Err("root_target backlink mismatch");
        }
        for (i, &k) in self.kinds.iter().enumerate() {
            if !k.is_comb() {
                return Err("non-combinator cell in package");
            }
            for s in 0..k.port_count() {
                let p = Port::new(i as u32, s as u8);
                let q = self.ports[i][s];
                if q == cap {
                    if p != self.root_target {
                        return Err("multiple ports wired to RootCap");
                    }
                    continue;
                }
                if q.node() >= n || q.slot() >= self.kinds[q.node()].port_count() {
                    return Err("port target out of bounds");
                }
                if self.ports[q.node()][q.slot()] != p {
                    return Err("wire table not involutive");
                }
                if q == p {
                    return Err("self-loop on single port");
                }
                if s == 0 && q.slot() == 0 {
                    return Err("active cut present in Package");
                }
            }
        }
        // Check every principal path reaches `cap` (no vicious circles of length >= 1).
        for i in 0..n {
            let mut cur = i;
            let mut hops = 0usize;
            loop {
                let next = self.ports[cur][0];
                if next == cap {
                    break;
                }
                // Since there are no cuts, `next.slot() != 0`, so we exit `next.node()` via slot 0.
                cur = next.node();
                hops += 1;
                if hops > n {
                    return Err("vicious circle detected along principal path");
                }
            }
        }
        Ok(())
    }

    /// Compact human-readable fingerprint/formula for logs and reaction tables.
    pub fn pretty(&self) -> String {
        // Detect standard named combinators first for readability, always paired with
        // cell vector if non-standard.
        let mut s = String::new();
        s.push_str(&format!(
            "Pkg({}; root->{}:s{}; ",
            self.kinds.len(),
            self.root_target.node(),
            self.root_target.slot()
        ));
        for (i, &k) in self.kinds.iter().enumerate() {
            if i > 0 {
                s.push_str(", ");
            }
            s.push_str(&format!("{}:{}", i, k.short_name()));
            if k.port_count() == 3 {
                let p1 = self.ports[i][1];
                let p2 = self.ports[i][2];
                let fmt_p = |p: Port| {
                    if p.node() == self.kinds.len() {
                        "R".to_string()
                    } else {
                        format!("{}:s{}", p.node(), p.slot())
                    }
                };
                s.push_str(&format!("({},{})", fmt_p(p1), fmt_p(p2)));
            }
        }
        s.push(')');
        s
    }

    // --- Standard Molecule Constructors ---

    /// Nullary eraser package `ε` (`1 ε`).
    pub fn era() -> Self {
        ScratchBuilder::build(|b| {
            let e = b.add_cell(CellKind::Era);
            Port::new(e, 0)
        })
    }

    /// Identity `I = λx. x` (`1 γ₀`: `prin=root, aux1↔aux2`).
    pub fn identity() -> Self {
        ScratchBuilder::build(|b| {
            let c = b.add_cell(CellKind::Con0);
            b.link(Port::new(c, 1), Port::new(c, 2));
            Port::new(c, 0)
        })
    }

    /// Root-active self-wired duplicator `R_δ = δ(aux1 ↔ aux2)` (`1 δ`).
    pub fn root_dup() -> Self {
        ScratchBuilder::build(|b| {
            let d = b.add_cell(CellKind::Dup);
            b.link(Port::new(d, 1), Port::new(d, 2));
            Port::new(d, 0)
        })
    }

    /// Constant combinator `K = λx. λy. x` (`2 γ₀, 1 ε`).
    pub fn k_comb() -> Self {
        ScratchBuilder::build(|b| {
            let gx = b.add_cell(CellKind::Con0);
            let gy = b.add_cell(CellKind::Con0);
            let er = b.add_cell(CellKind::Era);
            b.link(Port::new(gx, 2), Port::new(gy, 0));
            b.link(Port::new(gy, 1), Port::new(er, 0));
            b.link(Port::new(gx, 1), Port::new(gy, 2));
            Port::new(gx, 0)
        })
    }

    /// False / second-projection combinator `F = λx. λy. y` (`2 γ₀, 1 ε`).
    pub fn false_comb() -> Self {
        ScratchBuilder::build(|b| {
            let gx = b.add_cell(CellKind::Con0);
            let gy = b.add_cell(CellKind::Con0);
            let er = b.add_cell(CellKind::Era);
            b.link(Port::new(gx, 1), Port::new(er, 0));
            b.link(Port::new(gx, 2), Port::new(gy, 0));
            b.link(Port::new(gy, 1), Port::new(gy, 2));
            Port::new(gx, 0)
        })
    }

    /// Fontana Level-1 projector `A_{i,j} = λx_1 ... λx_i. x_j` (`1 <= j <= i`).
    /// Cell counts: `i` `γ₀` cells and `i - 1` `ε` cells (`0` `δ`, `0` `γ₁`).
    pub fn projector(i: usize, j: usize) -> Self {
        assert!(i >= 1 && j >= 1 && j <= i);
        ScratchBuilder::build(|b| {
            let mut lams = Vec::with_capacity(i);
            for _ in 0..i {
                lams.push(b.add_cell(CellKind::Con0));
            }
            for k in 0..(i - 1) {
                b.link(Port::new(lams[k], 2), Port::new(lams[k + 1], 0));
            }
            for (idx, &lam) in lams.iter().enumerate() {
                if idx + 1 == j {
                    b.link(Port::new(lam, 1), Port::new(lams[i - 1], 2));
                } else {
                    let er = b.add_cell(CellKind::Era);
                    b.link(Port::new(lam, 1), Port::new(er, 0));
                }
            }
            Port::new(lams[0], 0)
        })
    }

    /// Template duplicator enzyme `Δ = λx. (x ⊗ x)` (`1 γ₀, 1 γ₁, 1 δ, 0 ε`).
    /// Colliding `Δ` with any `δ`-free package `M` produces `M ⊗ M --CLEAVE--> M + M`!
    pub fn delta_duplicator() -> Self {
        ScratchBuilder::build(|b| {
            let lam = b.add_cell(CellKind::Con0);
            let dup = b.add_cell(CellKind::Dup);
            let ten = b.add_cell(CellKind::Con1);
            b.link(Port::new(lam, 1), Port::new(dup, 0));
            b.link(Port::new(lam, 2), Port::new(ten, 0));
            b.link(Port::new(dup, 1), Port::new(ten, 1));
            b.link(Port::new(dup, 2), Port::new(ten, 2));
            Port::new(lam, 0)
        })
    }

    /// 3-cell `δ`-free recruiter `Amp_δ = γ₀(γ₁(x, y), γ₁(x, y))` (`1 γ₀, 2 γ₁`):
    /// colliding `Amp_δ + R_δ` under `commute_con0_con1 = false` recruits `+1 δ` from
    /// the monomer bath (`COMM-γ1,δ` + `ANNI-γ1` + `CLEAVE`) to yield `R_δ + R_δ`!
    pub fn delta_recruiter() -> Self {
        ScratchBuilder::build(|b| {
            let lam = b.add_cell(CellKind::Con0);
            let fan = b.add_cell(CellKind::Con1);
            let ten = b.add_cell(CellKind::Con1);
            b.link(Port::new(lam, 1), Port::new(fan, 0));
            b.link(Port::new(lam, 2), Port::new(ten, 0));
            b.link(Port::new(fan, 1), Port::new(ten, 1));
            b.link(Port::new(fan, 2), Port::new(ten, 2));
            Port::new(lam, 0)
        })
    }

    /// **Lafont §2.6 Genetic Code `!π` with Passive `γ₁` Guard (`encode_lafont_code`):**
    /// Given ANY reduced 1-root package `π` containing `n` `δ`-cells, strips all `n`
    /// `δ`-cells, bundles the resulting `3n + 1` ports `(p_1, a_{1,1}, a_{1,2}, ...,
    /// p_n, a_{n,1}, a_{n,2}, root)` onto a right-spine of `3n` `γ₀`-cells, and wraps
    /// the root in the non-cleavable 2-cell `γ₁` guard `G(X) = γ₁(x, γ₀(x, X))`.
    ///
    /// Properties under polarity-strict reduction (`commute_con0_con1 = false`):
    /// - `!π` has **zero `δ`-cells** (`!π.has_dup() == false`), so `Δ + !π -> !π + !π`
    ///   copies `!π` faithfully using monomers from the finite bath!
    /// - `!π` is **passive in operator position**: `app(!π, Y)` hits `γ₀ ⋈ γ₁` at step 1
    ///   and bounces elastically without polymer condensation!
    /// - `!π` is **non-cleavable** (`can_cleave_con1` sees both ports of root `γ₁` meet
    ///   the inner `γ₀` lock cell) and is decoded specifically by [`Self::decoder_for_dups`].
    pub fn encode_lafont_code(&self) -> (Self, usize) {
        let dup_indices: Vec<usize> = self
            .kinds
            .iter()
            .enumerate()
            .filter_map(|(i, &k)| (k == CellKind::Dup).then_some(i))
            .collect();
        let n_dup = dup_indices.len();
        let old_cap = Port::new(self.kinds.len() as u32, 0);

        let pkg = ScratchBuilder::build(|b| {
            let mut old_to_new = vec![u32::MAX; self.kinds.len()];
            for (i, &k) in self.kinds.iter().enumerate() {
                if k != CellKind::Dup {
                    old_to_new[i] = b.add_cell(k);
                }
            }

            let inner_root = if n_dup == 0 {
                // Wire all internal edges of `self` and expose `self.root_target`.
                for (i, &k) in self.kinds.iter().enumerate() {
                    for s in 0..k.port_count() {
                        let p = Port::new(i as u32, s as u8);
                        let q = self.ports[i][s];
                        if q != old_cap && p.0 < q.0 {
                            b.link(
                                Port::new(old_to_new[p.node()], p.slot() as u8),
                                Port::new(old_to_new[q.node()], q.slot() as u8),
                            );
                        }
                    }
                }
                Port::new(
                    old_to_new[self.root_target.node()],
                    self.root_target.slot() as u8,
                )
            } else {
                // Allocate the `3 * n_dup` spine `γ₀` cells:
                let spine_len = 3 * n_dup;
                let mut spine = Vec::with_capacity(spine_len);
                for _ in 0..spine_len {
                    spine.push(b.add_cell(CellKind::Con0));
                }
                for t in 0..(spine_len - 1) {
                    b.link(Port::new(spine[t], 2), Port::new(spine[t + 1], 0));
                }

                let mut dup_rank = vec![usize::MAX; self.kinds.len()];
                for (rank, &di) in dup_indices.iter().enumerate() {
                    dup_rank[di] = rank;
                }
                let map_endpoint = |p: Port| -> Port {
                    if p == old_cap {
                        Port::new(spine[spine_len - 1], 2)
                    } else if self.kinds[p.node()] == CellKind::Dup {
                        let r = dup_rank[p.node()];
                        Port::new(spine[3 * r + p.slot()], 1)
                    } else {
                        Port::new(old_to_new[p.node()], p.slot() as u8)
                    }
                };

                b.link(map_endpoint(self.root_target), map_endpoint(old_cap));
                for (i, &k) in self.kinds.iter().enumerate() {
                    for s in 0..k.port_count() {
                        let p = Port::new(i as u32, s as u8);
                        let q = self.ports[i][s];
                        if q != old_cap && p.0 < q.0 {
                            b.link(map_endpoint(p), map_endpoint(q));
                        }
                    }
                }
                Port::new(spine[0], 0)
            };

            // Wrap `inner_root` in the 2-cell passive `γ₁` guard `G(X) = γ₁(x, γ₀(x, X))`:
            let guard_g = b.add_cell(CellKind::Con1);
            let guard_c = b.add_cell(CellKind::Con0);
            b.link(Port::new(guard_g, 1), Port::new(guard_c, 1));
            b.link(Port::new(guard_g, 2), Port::new(guard_c, 0));
            b.link(Port::new(guard_c, 2), inner_root);
            Port::new(guard_g, 0)
        });
        (pkg, n_dup)
    }

    /// **Lafont §2.6 Ribosome / Decoder `D_n` (`decoder_for_dups`):**
    /// Builds the cut-free, vicious-circle-free decoder package `D_n` (`3n + 2` `γ₀`
    /// cells, `1` `γ₁` receptor cell, and `n` `δ` cells) such that:
    /// - `app(D_n, !π)` reduces in `3n + 3` pure `ANNI` steps to `π` (zero `COMM` steps!),
    /// - under `commute_con0_con1 = false`, colliding `D_n` with any `γ₀`-headed enzyme
    ///   (including `D_n` or `Δ`) hits `γ₁ ⋈ γ₀` and bounces elastically!
    pub fn decoder_for_dups(n_dup: usize) -> Self {
        ScratchBuilder::build(|b| {
            let lam = b.add_cell(CellKind::Con0);
            let ug = b.add_cell(CellKind::Con1);
            let uc = b.add_cell(CellKind::Con0);
            b.link(Port::new(lam, 1), Port::new(ug, 0));
            b.link(Port::new(ug, 1), Port::new(uc, 1));
            b.link(Port::new(ug, 2), Port::new(uc, 0));

            if n_dup == 0 {
                b.link(Port::new(uc, 2), Port::new(lam, 2));
                return Port::new(lam, 0);
            }

            let spine_len = 3 * n_dup;
            let mut des = Vec::with_capacity(spine_len);
            for _ in 0..spine_len {
                des.push(b.add_cell(CellKind::Con0));
            }
            let mut dups = Vec::with_capacity(n_dup);
            for _ in 0..n_dup {
                dups.push(b.add_cell(CellKind::Dup));
            }

            b.link(Port::new(uc, 2), Port::new(des[0], 0));
            for t in 0..(spine_len - 1) {
                b.link(Port::new(des[t], 2), Port::new(des[t + 1], 0));
            }
            b.link(Port::new(des[spine_len - 1], 2), Port::new(lam, 2));

            for (r, &d) in dups.iter().enumerate() {
                b.link(Port::new(des[3 * r], 1), Port::new(d, 0));
                b.link(Port::new(des[3 * r + 1], 1), Port::new(d, 1));
                b.link(Port::new(des[3 * r + 2], 1), Port::new(d, 2));
            }

            Port::new(lam, 0)
        })
    }

    /// **Substrate-Specific Guarded Polymerase `P_copy` (`guarded_polymerase`):**
    /// 9-cell enzyme (`4 γ₀, 4 γ₁, 1 δ, 0 ε`) that:
    /// - bounces elastically (`IrreducibleCut`) off every `γ₀`-headed enzyme (including
    ///   `P_copy` itself and `D_n`) under `commute_con0_con1 = false`, so enzymes never
    ///   cannibalize each other;
    /// - unwraps any `γ₁`-guarded `δ`-free genome `!π = G(X)`, duplicates `X` with its
    ///   single `δ`, re-wraps both copies in fresh `G` guards, and cleaves at its root
    ///   `γ₁` into `!π + !π`!
    ///
    /// Together with `D_1 = decoder_for_dups(1)`, `{P_copy, D_1, !P_copy, !D_1}` forms an
    /// exact 4-species algebraically closed (`S ∘ S = S`) and self-maintaining polymerase–
    /// ribosome–genome organisation under polarity-strict combinators!
    pub fn guarded_polymerase() -> Self {
        ScratchBuilder::build(|b| {
            let lam = b.add_cell(CellKind::Con0);
            let ug = b.add_cell(CellKind::Con1);
            let uc = b.add_cell(CellKind::Con0);
            let dup = b.add_cell(CellKind::Dup);
            let ten = b.add_cell(CellKind::Con1);
            let g1 = b.add_cell(CellKind::Con1);
            let c1 = b.add_cell(CellKind::Con0);
            let g2 = b.add_cell(CellKind::Con1);
            let c2 = b.add_cell(CellKind::Con0);

            b.link(Port::new(lam, 1), Port::new(ug, 0));
            b.link(Port::new(ug, 1), Port::new(uc, 1));
            b.link(Port::new(ug, 2), Port::new(uc, 0));
            b.link(Port::new(uc, 2), Port::new(dup, 0));

            b.link(Port::new(lam, 2), Port::new(ten, 0));
            b.link(Port::new(ten, 1), Port::new(g1, 0));
            b.link(Port::new(ten, 2), Port::new(g2, 0));

            b.link(Port::new(g1, 1), Port::new(c1, 1));
            b.link(Port::new(g1, 2), Port::new(c1, 0));
            b.link(Port::new(c1, 2), Port::new(dup, 1));

            b.link(Port::new(g2, 1), Port::new(c2, 1));
            b.link(Port::new(g2, 2), Port::new(c2, 0));
            b.link(Port::new(c2, 2), Port::new(dup, 2));

            Port::new(lam, 0)
        })
    }

    /// 5-cell `δ`-free witness `M_5 = γ₀(I, γ₀(I, I))` (`5 γ₀`) whose collision with `Δ`
    /// exhibits two distinct `COMM-γ0,δ` tie-breaks with peak `δ` borrowing `2` vs `3`.
    pub fn schedule_witness_m5() -> Self {
        ScratchBuilder::build(|b| {
            let root = b.add_cell(CellKind::Con0);
            let i_left = b.add_cell(CellKind::Con0);
            let k_mid = b.add_cell(CellKind::Con0);
            let i_rl = b.add_cell(CellKind::Con0);
            let i_rr = b.add_cell(CellKind::Con0);

            b.link(Port::new(root, 1), Port::new(i_left, 0));
            b.link(Port::new(i_left, 1), Port::new(i_left, 2));

            b.link(Port::new(root, 2), Port::new(k_mid, 0));
            b.link(Port::new(k_mid, 1), Port::new(i_rl, 0));
            b.link(Port::new(k_mid, 2), Port::new(i_rr, 0));
            b.link(Port::new(i_rl, 1), Port::new(i_rl, 2));
            b.link(Port::new(i_rr, 1), Port::new(i_rr, 2));

            Port::new(root, 0)
        })
    }

    /// General `(8m + 5)`-cell self-replicator family `R_m` (`m >= 2`) under full
    /// Lafont commutation (`commute_con0_con1 = true`):
    /// - Cell counts: `[5m + 6, 3m - 3, 1, 1]` (`8m + 5` cells total, always odd, with
    ///   strictly **1** `δ`-cell for every `m`!);
    /// - Productive homocollision: `R_m + R_m -> m R_m + E` (`Δr = m - 2, Δe = +1`);
    /// - Catabolic channels: `R_m + E -> E`, `E + R_m -> E`, `E + E -> E`.
    ///
    /// Phase transition in well-mixed mass-action kinetics:
    /// - `m = 3` (`R_29`, `Δr = +1`): subcritical (`e = r` nullcline has `dr/dt < 0`),
    ///   spiraling into `1 x E` extinction under random pairing;
    /// - `m = 4` (`R_37`, `Δr = +2`): critical boundary (`dr/dt = 0` at leading order on `e = r`);
    /// - `m >= 5` (`R_45`, `Δr >= +3`): supercritical! Growth at low `e/r` balances
    ///   finite-bath throttling (`p_commit = 2 / (m - 2)` on `e = ...`), sustaining an
    ///   endogenous homeostatic steady state for millions of collisions with zero chemostat!
    pub fn replicator_m(m: usize) -> Self {
        assert!(m >= 2, "replicator_m requires m >= 2 daughter copies");
        ScratchBuilder::build(|b| {
            // 1. Outer wrapper `W(P_m, Q) = λx. ((x P_m) Q)` (`3 γ₀`)
            let ol = b.add_cell(CellKind::Con0);
            let oa = b.add_cell(CellKind::Con0);
            let ob = b.add_cell(CellKind::Con0);
            b.link(Port::new(ol, 1), Port::new(oa, 0));
            b.link(Port::new(ol, 2), Port::new(ob, 2));
            b.link(Port::new(oa, 2), Port::new(ob, 0));

            // 2. `γ₁`-copyable duplicator module `Q = γ₀(δ(x,y), γ₀(x,y))` (`2 γ₀, 1 δ`)
            let qd = b.add_cell(CellKind::Con0);
            let qy = b.add_cell(CellKind::Con0);
            let qf = b.add_cell(CellKind::Dup);
            b.link(Port::new(ob, 1), Port::new(qd, 0));
            b.link(Port::new(qd, 1), Port::new(qf, 0));
            b.link(Port::new(qd, 2), Port::new(qy, 0));
            b.link(Port::new(qy, 1), Port::new(qf, 1));
            b.link(Port::new(qy, 2), Port::new(qf, 2));

            // 3. Input spine `h, j, k` (`3 γ₀`) receiving `(P_R, Q_R, Q_L)`
            let h = b.add_cell(CellKind::Con0);
            let j = b.add_cell(CellKind::Con0);
            let k = b.add_cell(CellKind::Con0);
            b.link(Port::new(oa, 1), Port::new(h, 0));
            b.link(Port::new(h, 2), Port::new(j, 0));
            b.link(Port::new(j, 2), Port::new(k, 0));

            // 4. Balanced `Con1` fan tree at `k:1` producing `2m - 2` copies of `Q_L`
            //    (`2m - 3` `Con1` cells):
            let q_needed = 2 * m - 2;
            let mut q_leaves = VecDeque::with_capacity(q_needed);
            let f0 = b.add_cell(CellKind::Con1);
            b.link(Port::new(k, 1), Port::new(f0, 0));
            q_leaves.push_back(Port::new(f0, 1));
            q_leaves.push_back(Port::new(f0, 2));
            while q_leaves.len() < q_needed {
                let parent_aux = q_leaves.pop_front().unwrap();
                let fn_cell = b.add_cell(CellKind::Con1);
                b.link(parent_aux, Port::new(fn_cell, 0));
                q_leaves.push_back(Port::new(fn_cell, 1));
                q_leaves.push_back(Port::new(fn_cell, 2));
            }
            let q_leaves: Vec<Port> = q_leaves.into_iter().collect();

            // 5. `m - 1` `P`-duplication stages (`2m - 2` `Con0` cells) turning `h:1` into
            //    `m` copies of `P_m`:
            let mut p_avail = VecDeque::with_capacity(m);
            p_avail.push_back(Port::new(h, 1));
            for s in 0..(m - 1) {
                let p_in = p_avail.pop_front().unwrap();
                let q_src = if s == 0 {
                    Port::new(j, 1)
                } else {
                    q_leaves[s - 1]
                };
                let vs = b.add_cell(CellKind::Con0);
                let ws = b.add_cell(CellKind::Con0);
                b.link(q_src, Port::new(vs, 0));
                b.link(p_in, Port::new(vs, 1));
                b.link(Port::new(vs, 2), Port::new(ws, 0));
                p_avail.push_back(Port::new(ws, 1));
                p_avail.push_back(Port::new(ws, 2));
            }
            let p_leaves: Vec<Port> = p_avail.into_iter().collect();

            // 6. Output `Con1` tree at `k:2` with `m + 1` leaves (`m` `Con1` cells):
            //    `m` daughter wrappers `W(P_i, Q_i)` + `1` `Era` cell!
            let out_needed = m + 1;
            let mut out_leaves = VecDeque::with_capacity(out_needed);
            let t0 = b.add_cell(CellKind::Con1);
            b.link(Port::new(k, 2), Port::new(t0, 0));
            out_leaves.push_back(Port::new(t0, 1));
            out_leaves.push_back(Port::new(t0, 2));
            while out_leaves.len() < out_needed {
                let parent_aux = out_leaves.pop_front().unwrap();
                let tn_cell = b.add_cell(CellKind::Con1);
                b.link(parent_aux, Port::new(tn_cell, 0));
                out_leaves.push_back(Port::new(tn_cell, 1));
                out_leaves.push_back(Port::new(tn_cell, 2));
            }
            let out_leaves: Vec<Port> = out_leaves.into_iter().collect();

            for i in 0..m {
                let dl = b.add_cell(CellKind::Con0);
                let da = b.add_cell(CellKind::Con0);
                let db = b.add_cell(CellKind::Con0);
                b.link(out_leaves[i], Port::new(dl, 0));
                b.link(Port::new(dl, 1), Port::new(da, 0));
                b.link(Port::new(dl, 2), Port::new(db, 2));
                b.link(Port::new(da, 2), Port::new(db, 0));
                b.link(Port::new(da, 1), p_leaves[i]);
                b.link(Port::new(db, 1), q_leaves[(m - 2) + i]);
            }
            let er = b.add_cell(CellKind::Era);
            b.link(out_leaves[m], Port::new(er, 0));

            Port::new(ol, 0)
        })
    }

    /// 29-cell self-replicating package `R = R_3` (`21 γ₀, 6 γ₁, 1 δ, 1 ε`) under full
    /// Lafont commutation (`commute_con0_con1 = true`):
    /// - `R + R -> 3 R + E` (92 interactions + 1 `APP` + 3 `CLEAVE`s),
    /// - `R + E -> E` (42 interactions),
    /// - `E + R -> E` (44 interactions),
    /// - `E + E -> E` (2 interactions),
    /// forming a closed, mass-conserving 2-species turnover cycle `2 R + E -> 3 R + 2 E
    /// -> 2 R + 2 E -> 2 R + E` in a finite bath (e.g. `[22, 9, 12, 13]`).
    ///
    /// Internally `R = W(P, Q) = λx. ((x P) Q)` packages a 23-cell `δ`-free program `P`
    /// (copied by `δ`) alongside a 3-cell `γ₁`-free `δ`-duplicator `Q` (copied by `γ₁`).
    pub fn replicator_29() -> Self {
        ScratchBuilder::build(|b| {
            use CellKind::{Con0 as A, Con1 as B, Dup as D, Era as E};
            let kinds = [
                A, A, A, A, A, D, A, A, A, A, A, A, A, B, B, B, B, B, B, E, A, A, A, A, A, A, A,
                A, A,
            ];
            let ids: Vec<u32> = kinds.iter().map(|&k| b.add_cell(k)).collect();
            let p = |idx: usize, slot: u8| Port::new(ids[idx], slot);

            // Named indices matching the 29-row specification:
            let (ol, oa, ob) = (0, 1, 2);
            let (qd, qy, qf) = (3, 4, 5);
            let (h, j, k, v, w, z, t) = (6, 7, 8, 9, 10, 11, 12);
            let (f, g, l, tt, u, vv, e) = (13, 14, 15, 16, 17, 18, 19);
            let (l1, a1, b1) = (20, 21, 22);
            let (l2, a2, b2) = (23, 24, 25);
            let (l3, a3, b3) = (26, 27, 28);

            let edges = [
                (p(ol, 1), p(oa, 0)),
                (p(ol, 2), p(ob, 2)),
                (p(oa, 1), p(h, 0)),
                (p(oa, 2), p(ob, 0)),
                (p(ob, 1), p(qd, 0)),
                (p(qd, 1), p(qf, 0)),
                (p(qd, 2), p(qy, 0)),
                (p(qy, 1), p(qf, 1)),
                (p(qy, 2), p(qf, 2)),
                (p(h, 1), p(v, 1)),
                (p(h, 2), p(j, 0)),
                (p(j, 1), p(v, 0)),
                (p(j, 2), p(k, 0)),
                (p(k, 1), p(f, 0)),
                (p(k, 2), p(tt, 0)),
                (p(v, 2), p(w, 0)),
                (p(w, 1), p(a1, 1)),
                (p(w, 2), p(z, 1)),
                (p(z, 0), p(g, 1)),
                (p(z, 2), p(t, 0)),
                (p(t, 1), p(a2, 1)),
                (p(t, 2), p(a3, 1)),
                (p(f, 1), p(g, 0)),
                (p(f, 2), p(l, 0)),
                (p(g, 2), p(b1, 1)),
                (p(l, 1), p(b2, 1)),
                (p(l, 2), p(b3, 1)),
                (p(tt, 1), p(u, 0)),
                (p(tt, 2), p(vv, 0)),
                (p(u, 1), p(l1, 0)),
                (p(u, 2), p(l2, 0)),
                (p(vv, 1), p(l3, 0)),
                (p(vv, 2), p(e, 0)),
                (p(l1, 1), p(a1, 0)),
                (p(l1, 2), p(b1, 2)),
                (p(a1, 2), p(b1, 0)),
                (p(l2, 1), p(a2, 0)),
                (p(l2, 2), p(b2, 2)),
                (p(a2, 2), p(b2, 0)),
                (p(l3, 1), p(a3, 0)),
                (p(l3, 2), p(b3, 2)),
                (p(a3, 2), p(b3, 0)),
            ];
            for (u_port, v_port) in edges {
                b.link(u_port, v_port);
            }
            p(ol, 0)
        })
    }
}

impl fmt::Debug for Package {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.pretty())
    }
}

/// Helper for constructing reduced `Package`s and immediately canonicalizing them.
pub struct ScratchBuilder {
    arena: ScratchArena,
}

impl ScratchBuilder {
    pub fn build<F: FnOnce(&mut Self) -> Port>(f: F) -> Package {
        let mut sb = Self {
            arena: ScratchArena::with_capacity(32),
        };
        let cap = sb.arena.alloc_raw(CellKind::RootCap);
        let root_port = f(&mut sb);
        sb.link(Port::new(cap, 0), root_port);
        let pkg = sb
            .arena
            .extract_canonical_package(cap)
            .expect("ScratchBuilder net must be connected to RootCap");
        pkg.verify_reduced()
            .expect("ScratchBuilder net must be reduced");
        pkg
    }

    pub fn add_cell(&mut self, kind: CellKind) -> u32 {
        assert!(kind.is_comb());
        self.arena.alloc_raw(kind)
    }

    pub fn link(&mut self, a: Port, b: Port) {
        self.arena.link_passive(a, b);
    }
}

/// Outcome of a conserved-bath collision `app(A, B)` in [`ScratchArena`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CollisionOutcome {
    pub products: Vec<Package>,
    pub steps: usize,
    /// Maximum deficit `(bath_0 - bath_t)` observed for each monomer species `[γ0, γ1, δ, ε]`.
    pub peak_borrowed: Bath,
}

/// Reusable flat arena for transactional finite-bath interaction-combinator reduction.
pub struct ScratchArena {
    kinds: Vec<CellKind>,
    ports: Vec<[Port; 3]>,
    free_list: Vec<u32>,
    /// Priority 0: bath-refunding interactions (`ANNI-*`, `VOID`).
    refund_q: VecDeque<(u32, u32)>,
    /// Priority 1: bath-consuming interactions (`ERAS-*`, `COMM-*`).
    spend_q: VecDeque<(u32, u32)>,
    live_comb_cells: usize,
}

impl ScratchArena {
    pub fn with_capacity(cap: usize) -> Self {
        Self {
            kinds: Vec::with_capacity(cap),
            ports: Vec::with_capacity(cap),
            free_list: Vec::with_capacity(cap),
            refund_q: VecDeque::with_capacity(cap),
            spend_q: VecDeque::with_capacity(cap),
            live_comb_cells: 0,
        }
    }

    pub fn clear(&mut self) {
        self.kinds.clear();
        self.ports.clear();
        self.free_list.clear();
        self.refund_q.clear();
        self.spend_q.clear();
        self.live_comb_cells = 0;
    }

    #[inline]
    fn alloc_raw(&mut self, kind: CellKind) -> u32 {
        if kind.is_comb() {
            self.live_comb_cells += 1;
        }
        if let Some(id) = self.free_list.pop() {
            self.kinds[id as usize] = kind;
            self.ports[id as usize] = [Port::NONE; 3];
            id
        } else {
            let id = self.kinds.len() as u32;
            self.kinds.push(kind);
            self.ports.push([Port::NONE; 3]);
            id
        }
    }

    #[inline]
    fn free_cell(&mut self, id: u32) {
        let k = self.kinds[id as usize];
        debug_assert_ne!(k, CellKind::Free);
        if k.is_comb() {
            self.live_comb_cells -= 1;
        }
        self.kinds[id as usize] = CellKind::Free;
        self.ports[id as usize] = [Port::NONE; 3];
        self.free_list.push(id);
    }

    #[inline]
    fn link_passive(&mut self, a: Port, b: Port) {
        self.ports[a.node()][a.slot()] = b;
        self.ports[b.node()][b.slot()] = a;
    }

    /// Connect two ports `a` and `b` and enqueue `(a.node, b.node)` if both are
    /// principal ports of combinator cells.
    #[inline]
    fn link_active(&mut self, a: Port, b: Port) {
        if a == b {
            // Closed 0-cell wire loop (`vicious circle of length 0`, e.g. `I I` inside a closed wire):
            // carries 0 combinator cells and has no ports to update!
            return;
        }
        self.ports[a.node()][a.slot()] = b;
        self.ports[b.node()][b.slot()] = a;
        if a.is_principal() && b.is_principal() {
            let ka = self.kinds[a.node()];
            let kb = self.kinds[b.node()];
            if ka.is_comb() && kb.is_comb() {
                let pair = if a.node_u32() <= b.node_u32() {
                    (a.node_u32(), b.node_u32())
                } else {
                    (b.node_u32(), a.node_u32())
                };
                if ka == kb {
                    self.refund_q.push_back(pair);
                } else {
                    self.spend_q.push_back(pair);
                }
            }
        }
    }

    /// Load a `Package` into this arena and return the `Port` representing its root.
    fn load_package(&mut self, pkg: &Package) -> Port {
        let n = pkg.kinds.len();
        let old_cap = Port::new(n as u32, 0);
        let mut map = Vec::with_capacity(n);
        for &k in &pkg.kinds {
            map.push(self.alloc_raw(k));
        }
        for i in 0..n {
            for s in 0..pkg.kinds[i].port_count() {
                let p = Port::new(i as u32, s as u8);
                let q = pkg.ports[i][s];
                if q == old_cap {
                    continue;
                }
                if p.0 < q.0 {
                    let pa = Port::new(map[i], s as u8);
                    let qa = Port::new(map[q.node()], q.slot() as u8);
                    self.link_passive(pa, qa);
                }
            }
        }
        Port::new(map[pkg.root_target.node()], pkg.root_target.slot() as u8)
    }

    /// Extract a canonical `Package` starting from `cap_id` (`CellKind::RootCap`).
    /// Returns `(Package, visited_comb_cells)`.
    fn extract_canonical_with_count(&self, cap_id: u32) -> Result<(Package, usize), AbortReason> {
        let start = self.ports[cap_id as usize][0];
        if start == Port::NONE || start.node_u32() == cap_id {
            return Err(AbortReason::DegenerateWire);
        }

        // Deterministic pre-order DFS from `start`!
        let mut old_to_new = vec![u32::MAX; self.kinds.len()];
        let mut order: Vec<u32> = Vec::new();
        let mut stack: Vec<Port> = vec![start];

        while let Some(enter_port) = stack.pop() {
            let nid = enter_port.node_u32();
            if nid == cap_id {
                continue;
            }
            let k = self.kinds[nid as usize];
            if !k.is_comb() {
                return Err(AbortReason::UnreducedOrDisconnectedCells);
            }
            if old_to_new[nid as usize] != u32::MAX {
                continue;
            }
            let new_idx = order.len() as u32;
            old_to_new[nid as usize] = new_idx;
            order.push(nid);

            // Push outgoing ports in reverse clockwise order from `enter_port.slot()`
            // so the stack pops them in deterministic clockwise order!
            let pc = k.port_count();
            let s0 = enter_port.slot();
            for step in (1..pc).rev() {
                let s = (s0 + step) % pc;
                let target = self.ports[nid as usize][s];
                stack.push(target);
            }
        }

        let m = order.len();
        let new_cap = Port::new(m as u32, 0);
        let mut new_kinds = Vec::with_capacity(m);
        let mut new_ports = vec![[Port::NONE; 3]; m];

        for (new_i, &old_nid) in order.iter().enumerate() {
            let k = self.kinds[old_nid as usize];
            new_kinds.push(k);
            for s in 0..k.port_count() {
                let q = self.ports[old_nid as usize][s];
                if q.node_u32() == cap_id {
                    new_ports[new_i][s] = new_cap;
                } else {
                    let mapped = old_to_new[q.node()];
                    if mapped == u32::MAX {
                        return Err(AbortReason::UnreducedOrDisconnectedCells);
                    }
                    if s == 0 && q.slot() == 0 {
                        // Unreduced principal-to-principal cut!
                        return Err(AbortReason::UnreducedOrDisconnectedCells);
                    }
                    new_ports[new_i][s] = Port::new(mapped, q.slot() as u8);
                }
            }
        }

        let root_target = Port::new(old_to_new[start.node()], start.slot() as u8);
        let pkg = Package {
            kinds: new_kinds,
            ports: new_ports,
            root_target,
        };
        // Check no vicious circle along principal paths inside `pkg`.
        if pkg.verify_reduced().is_err() {
            return Err(AbortReason::UnreducedOrDisconnectedCells);
        }
        Ok((pkg, m))
    }

    pub fn extract_canonical_package(&self, cap_id: u32) -> Option<Package> {
        self.extract_canonical_with_count(cap_id).ok().map(|(p, _)| p)
    }

    /// Execute a transactional collision `app(op, arg)` coupled to `bath`:
    /// - Draws `1 γ₀` from `bath` to build `app(op, arg)`;
    /// - Fires active pairs (refunding `ANNI`/`VOID` before spending `ERAS`/`COMM`);
    /// - Cleaves any disconnected root `γ₁(P₁, P₂)` tensors (refunding `1 γ₁` per cleave);
    /// - On ANY failure (`BathExhausted`, `IrreducibleCut`, `StepLimitExceeded`,
    ///   `UnreducedOrDisconnectedCells`), rolls `bath` back to its exact initial value!
    pub fn collide_packages(
        &mut self,
        op: &Package,
        arg: &Package,
        bath: &mut Bath,
        cfg: ReduceConfig,
    ) -> Result<CollisionOutcome, AbortReason> {
        let initial_bath = *bath;
        let expected_total_mass = initial_bath.add(op.cell_counts()).add(arg.cell_counts());

        // `APP` requires `1 γ₀` from the bath.
        if bath.0[0] == 0 {
            return Err(AbortReason::BathExhausted(0));
        }

        self.clear();
        let mut work_bath = initial_bath;
        work_bath.0[0] -= 1;
        let mut peak_borrowed = Bath([1, 0, 0, 0]);
        let update_peak = |init: &Bath, cur: &Bath, peak: &mut Bath| {
            for k in 0..4 {
                if cur.0[k] < init.0[k] {
                    let diff = init.0[k] - cur.0[k];
                    if diff > peak.0[k] {
                        peak.0[k] = diff;
                    }
                }
            }
        };

        let root_op = self.load_package(op);
        let root_arg = self.load_package(arg);
        let app_id = self.alloc_raw(CellKind::Con0);
        let cap_id = self.alloc_raw(CellKind::RootCap);

        self.link_active(Port::new(app_id, 0), root_op);
        self.link_active(Port::new(app_id, 1), root_arg);
        self.link_active(Port::new(app_id, 2), Port::new(cap_id, 0));

        let mut steps = 0usize;
        while let Some((u, v)) = self.refund_q.pop_front().or_else(|| self.spend_q.pop_front()) {
            // Confirm `(u, v)` is still a live principal-to-principal active pair.
            let ku = self.kinds[u as usize];
            let kv = self.kinds[v as usize];
            if !ku.is_comb() || !kv.is_comb() {
                continue;
            }
            if self.ports[u as usize][0] != Port::new(v, 0) {
                continue;
            }
            debug_assert_ne!(u, v, "principal port cannot connect to itself");

            if steps >= cfg.max_steps {
                return Err(AbortReason::StepLimitExceeded);
            }
            steps += 1;

            if ku == kv {
                match ku {
                    CellKind::Era => {
                        // `VOID`: `ε ⋈ ε -> ∅`, refund `+2 ε`
                        self.free_cell(u);
                        self.free_cell(v);
                        work_bath.0[3] += 2;
                    }
                    CellKind::Con0 | CellKind::Con1 | CellKind::Dup => {
                        // `ANNI`: splice `(u:1 ~ v:1)` and `(u:2 ~ v:2)`, refund `+2`!
                        // Note: matches Obend/HVM2 symmetric port convention `a1~b1, a2~b2`.
                        let idx = ku.bath_idx().unwrap();
                        // Read external neighbors carefully before mutating!
                        let u1 = self.ports[u as usize][1];
                        let u2 = self.ports[u as usize][2];
                        let v1 = self.ports[v as usize][1];
                        let v2 = self.ports[v as usize][2];

                        // Resolve potential internal wires among `{u:1, u:2, v:1, v:2}` by
                        // treating `(u:1 <-> v:1)` and `(u:2 <-> v:2)` as two bridge edges in a
                        // 4-port switchboard before freeing `u` and `v`!
                        self.splice_annihilation_pair(u, v, u1, u2, v1, v2);
                        self.free_cell(u);
                        self.free_cell(v);
                        work_bath.0[idx] += 2;
                    }
                    _ => unreachable!(),
                }
            } else if ku == CellKind::Era || kv == CellKind::Era {
                // `ERAS`: binary cell `b` meets eraser `e` -> spawn 2 erasers on `b:1, b:2`.
                // Bath update: `-1 ε`, `+1 kind(b)`.
                let (e_id, b_id, bk) = if ku == CellKind::Era {
                    (u, v, kv)
                } else {
                    (v, u, ku)
                };
                if work_bath.0[3] == 0 {
                    return Err(AbortReason::BathExhausted(3));
                }
                work_bath.0[3] -= 1;
                work_bath.0[bk.bath_idx().unwrap()] += 1;
                update_peak(&initial_bath, &work_bath, &mut peak_borrowed);

                let b1 = self.ports[b_id as usize][1];
                let b2 = self.ports[b_id as usize][2];
                let self_wired = b1 == Port::new(b_id, 2);
                self.free_cell(e_id);
                self.free_cell(b_id);

                let e1 = self.alloc_raw(CellKind::Era);
                let e2 = self.alloc_raw(CellKind::Era);
                if self_wired {
                    self.link_active(Port::new(e1, 0), Port::new(e2, 0));
                } else {
                    self.link_active(Port::new(e1, 0), b1);
                    self.link_active(Port::new(e2, 0), b2);
                }
            } else {
                // `COMM`: two distinct binary cells `ka != kb` pass through each other!
                if !cfg.commute_con0_con1
                    && ((ku == CellKind::Con0 && kv == CellKind::Con1)
                        || (ku == CellKind::Con1 && kv == CellKind::Con0))
                {
                    return Err(AbortReason::IrreducibleCut);
                }
                let iu = ku.bath_idx().unwrap();
                let iv = kv.bath_idx().unwrap();
                if work_bath.0[iu] == 0 {
                    return Err(AbortReason::BathExhausted(iu));
                }
                if work_bath.0[iv] == 0 {
                    return Err(AbortReason::BathExhausted(iv));
                }
                work_bath.0[iu] -= 1;
                work_bath.0[iv] -= 1;
                update_peak(&initial_bath, &work_bath, &mut peak_borrowed);

                let u1 = self.ports[u as usize][1];
                let u2 = self.ports[u as usize][2];
                let v1 = self.ports[v as usize][1];
                let v2 = self.ports[v as usize][2];
                let u_self = u1 == Port::new(u, 2);
                let v_self = v1 == Port::new(v, 2);
                let cross_11 = u1 == Port::new(v, 1);
                let cross_12 = u1 == Port::new(v, 2);
                let cross_21 = u2 == Port::new(v, 1);
                let cross_22 = u2 == Port::new(v, 2);

                self.free_cell(u);
                self.free_cell(v);

                // Spawn 2 copies of `kv` (`b_p1` facing `u1`, `b_p2` facing `u2`) and
                // 2 copies of `ku` (`a_q1` facing `v1`, `a_q2` facing `v2`):
                let b_p1 = self.alloc_raw(kv);
                let b_p2 = self.alloc_raw(kv);
                let a_q1 = self.alloc_raw(ku);
                let a_q2 = self.alloc_raw(ku);

                // Internal `K_{2,2}` cross-wires:
                self.link_passive(Port::new(b_p1, 1), Port::new(a_q1, 1));
                self.link_passive(Port::new(b_p1, 2), Port::new(a_q2, 1));
                self.link_passive(Port::new(b_p2, 1), Port::new(a_q1, 2));
                self.link_passive(Port::new(b_p2, 2), Port::new(a_q2, 2));

                // External boundary ports of `{u:1, u:2, v:1, v:2}`:
                // Map old port -> new principal port:
                // `u:1 -> b_p1:0`, `u:2 -> b_p2:0`, `v:1 -> a_q1:0`, `v:2 -> a_q2:0`.
                if u_self {
                    self.link_active(Port::new(b_p1, 0), Port::new(b_p2, 0));
                }
                if v_self {
                    self.link_active(Port::new(a_q1, 0), Port::new(a_q2, 0));
                }
                if cross_11 {
                    self.link_active(Port::new(b_p1, 0), Port::new(a_q1, 0));
                }
                if cross_12 {
                    self.link_active(Port::new(b_p1, 0), Port::new(a_q2, 0));
                }
                if cross_21 {
                    self.link_active(Port::new(b_p2, 0), Port::new(a_q1, 0));
                }
                if cross_22 {
                    self.link_active(Port::new(b_p2, 0), Port::new(a_q2, 0));
                }

                if !u_self && !cross_11 && !cross_12 {
                    self.link_active(Port::new(b_p1, 0), u1);
                }
                if !u_self && !cross_21 && !cross_22 {
                    self.link_active(Port::new(b_p2, 0), u2);
                }
                if !v_self && !cross_11 && !cross_21 {
                    self.link_active(Port::new(a_q1, 0), v1);
                }
                if !v_self && !cross_12 && !cross_22 {
                    self.link_active(Port::new(a_q2, 0), v2);
                }
            }
        }

        // Recursively cleave root `γ₁` (`CON_1`) cells whose two sub-packages are
        // disconnected!
        let mut caps = VecDeque::new();
        caps.push_back(cap_id);
        let mut final_caps = Vec::new();

        while let Some(cid) = caps.pop_front() {
            let root_p = self.ports[cid as usize][0];
            if cfg.cleave_root_con1
                && root_p.is_principal()
                && self.kinds[root_p.node()] == CellKind::Con1
            {
                let ten_id = root_p.node_u32();
                if self.can_cleave_con1(ten_id, cid) {
                    let left_p = self.ports[ten_id as usize][1];
                    let right_p = self.ports[ten_id as usize][2];
                    self.free_cell(cid);
                    self.free_cell(ten_id);
                    work_bath.0[1] += 1; // Refund cleaved `γ₁` to bath!

                    let cap_l = self.alloc_raw(CellKind::RootCap);
                    let cap_r = self.alloc_raw(CellKind::RootCap);
                    self.link_passive(Port::new(cap_l, 0), left_p);
                    self.link_passive(Port::new(cap_r, 0), right_p);
                    caps.push_back(cap_l);
                    caps.push_back(cap_r);
                    continue;
                }
            }
            final_caps.push(cid);
        }

        // Extract all canonical product packages and verify NO disconnected combinator
        // cells (such as unreachable vicious circles) were orphaned!
        let mut products = Vec::with_capacity(final_caps.len());
        let mut total_visited_cells = 0usize;
        for cid in final_caps {
            let (pkg, vis) = self.extract_canonical_with_count(cid)?;
            total_visited_cells += vis;
            products.push(pkg);
        }
        if total_visited_cells != self.live_comb_cells {
            return Err(AbortReason::UnreducedOrDisconnectedCells);
        }

        // Assert exact 4-vector mass conservation before committing `work_bath`!
        let mut prod_mass = work_bath;
        for p in &products {
            prod_mass = prod_mass.add(p.cell_counts());
        }
        assert_eq!(
            prod_mass, expected_total_mass,
            "mass conservation violated in ScratchArena::collide_packages"
        );

        *bath = work_bath;
        Ok(CollisionOutcome {
            products,
            steps,
            peak_borrowed,
        })
    }

    /// Check whether removing `ten_id` (`CellKind::Con1` whose slot 0 is `cap_id:0`)
    /// splits its `slot 1` and `slot 2` subgraphs into two completely disjoint components.
    fn can_cleave_con1(&self, ten_id: u32, cap_id: u32) -> bool {
        let p1 = self.ports[ten_id as usize][1];
        let p2 = self.ports[ten_id as usize][2];
        if p1.node_u32() == ten_id || p2.node_u32() == ten_id {
            return false;
        }
        // BFS from `p1.node()` avoiding `ten_id` and `cap_id`; check `p2.node()` is unreached!
        let mut seen = vec![false; self.kinds.len()];
        let mut q = VecDeque::new();
        seen[p1.node()] = true;
        q.push_back(p1.node_u32());
        while let Some(nid) = q.pop_front() {
            if nid == p2.node_u32() {
                return false;
            }
            let k = self.kinds[nid as usize];
            for s in 0..k.port_count() {
                let nxt = self.ports[nid as usize][s].node_u32();
                if nxt == ten_id || nxt == cap_id {
                    if nid == p1.node_u32()
                        && self.ports[nid as usize][s] == Port::new(ten_id, 1)
                    {
                        continue;
                    }
                    // If `p1`'s component reaches `Port::new(ten_id, 2)`, they are connected!
                    if self.ports[nid as usize][s] == Port::new(ten_id, 2) {
                        return false;
                    }
                    continue;
                }
                if !seen[nxt as usize] {
                    seen[nxt as usize] = true;
                    q.push_back(nxt);
                }
            }
        }
        true
    }

    /// Exact switchboard splicing for `ANNI` between binary cells `u` and `v`,
    /// handling all combinations of internal wires among `{u:1, u:2, v:1, v:2}`!
    fn splice_annihilation_pair(
        &mut self,
        u: u32,
        v: u32,
        u1: Port,
        u2: Port,
        v1: Port,
        v2: Port,
    ) {
        let internal = [
            Port::new(u, 1),
            Port::new(u, 2),
            Port::new(v, 1),
            Port::new(v, 2),
        ];
        let ext = [u1, u2, v1, v2];
        let is_int = |p: Port| -> Option<usize> { internal.iter().position(|&x| x == p) };
        // `ANNI` bridges index `0 <-> 2` (`u:1 <-> v:1`) and `1 <-> 3` (`u:2 <-> v:2`).
        let bridge = [2usize, 3usize, 0usize, 1usize];

        let mut handled = [false; 4];
        for start_i in 0..4 {
            if handled[start_i] {
                continue;
            }
            // Only start open paths from internal ports whose `ext` leaves `{u, v}`!
            if is_int(ext[start_i]).is_some() {
                continue;
            }
            let end_a = ext[start_i];
            handled[start_i] = true;
            let mut cur = bridge[start_i];
            loop {
                handled[cur] = true;
                match is_int(ext[cur]) {
                    None => {
                        let end_b = ext[cur];
                        self.link_active(end_a, end_b);
                        break;
                    }
                    Some(next_int) => {
                        handled[next_int] = true;
                        cur = bridge[next_int];
                    }
                }
            }
        }
        // Any remaining `handled[i] == false` ports form a closed 0-cell wire loop,
        // which carries 0 cells and needs no port writes.
    }
}
