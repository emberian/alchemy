//! Database-style sharing-graph cubical normaliser (`DimArena`, `CofArena`, `CubicalEngine`).
//!
//! Architecture (see `notes/03-cubical-sharing-normaliser.md`):
//! 1. [`DimArena`]: Exact free De Morgan interval algebra (`0, 1, i, ~r, r ∧ s, r ∨ s`)
//!    via canonical hash-consed ROBDDs over `2d` positive signed literals `(i_v⁺, i_v⁻)`,
//!    supporting `O(1)` equality, memoised De Morgan reversal, and parallel substitution.
//! 2. [`CofArena`]: Arbitrary-dimension generalization of `FaceIdeal4` via canonical
//!    downward-closed Ternary Decision Diagrams (`CofId`), with exact De Morgan connection
//!    pullback (`eq0`, `eq1`, `pullback`) and left-adjoint existential support projection.
//! 3. [`CubicalEngine`]: Hash-consed term/value DAG with memoised `(Eval, Reindex, HComp,
//!    Transp, HitElim)` tables, support-projected cross-wall sharing, and Kan evaluation
//!    over `ℤ`, paths, `S¹`, suspensions (`S² = Susp S¹`, `S³ = Susp S²`), and joins
//!    (`S¹ ∗ S¹`), including Ljungström–Mörtberg's signed Brunerie term reducing to `-2`.

use std::collections::HashMap;
use std::fmt;

// ============================================================================
// 1. Free De Morgan Interval Store (`DimArena`)
// ============================================================================

/// Interned canonical element of the free De Morgan interval algebra.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct DimId(pub u32);

impl DimId {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct DimNode {
    /// `(dim_var << 1) | sign_bit` (`0` = positive `i_v⁺`, `1` = negated `i_v⁻`).
    lit: u32,
    low: DimId,
    high: DimId,
}

/// Interned parallel dimension substitution `σ = [s_0, ..., s_{k-1}]`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct DimSubId(pub u32);

impl DimSubId {
    pub const EMPTY: Self = Self(0);
}

/// Canonical ROBDD arena for the free De Morgan algebra on dimension variables `0..64`.
#[derive(Default)]
pub struct DimArena {
    nodes: Vec<DimNode>,
    intern: HashMap<DimNode, DimId>,
    and_memo: HashMap<(DimId, DimId), DimId>,
    or_memo: HashMap<(DimId, DimId), DimId>,
    rev_memo: HashMap<DimId, DimId>,
    subs: Vec<Vec<DimId>>,
    sub_intern: HashMap<Vec<DimId>, DimSubId>,
    subst_memo: HashMap<(DimId, DimSubId), DimId>,
    support_masks: Vec<u64>,
}

impl DimArena {
    pub fn new() -> Self {
        let mut s = Self {
            nodes: vec![
                DimNode {
                    lit: u32::MAX,
                    low: DimId::ZERO,
                    high: DimId::ZERO,
                },
                DimNode {
                    lit: u32::MAX,
                    low: DimId::ONE,
                    high: DimId::ONE,
                },
            ],
            support_masks: vec![0, 0],
            ..Self::default()
        };
        s.subs.push(Vec::new());
        s.sub_intern.insert(Vec::new(), DimSubId::EMPTY);
        s
    }

    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    fn mk(&mut self, lit: u32, low: DimId, high: DimId) -> DimId {
        if low == high {
            return low;
        }
        let n = DimNode { lit, low, high };
        if let Some(&id) = self.intern.get(&n) {
            return id;
        }
        let id = DimId(self.nodes.len() as u32);
        let v = (lit >> 1) as u32;
        let bit = if v < 64 { 1u64 << v } else { 0 };
        let mask = bit
            | self.support_masks[low.0 as usize]
            | self.support_masks[high.0 as usize];
        self.nodes.push(n);
        self.support_masks.push(mask);
        self.intern.insert(n, id);
        id
    }

    #[inline]
    pub fn support_mask(&self, d: DimId) -> u64 {
        self.support_masks[d.0 as usize]
    }

    pub fn var(&mut self, v: u16) -> DimId {
        self.mk((v as u32) << 1, DimId::ZERO, DimId::ONE)
    }

    pub fn not_var(&mut self, v: u16) -> DimId {
        self.mk(((v as u32) << 1) | 1, DimId::ZERO, DimId::ONE)
    }

    /// Interval meet `a ∧ b` in the free De Morgan algebra.
    pub fn meet(&mut self, a: DimId, b: DimId) -> DimId {
        if a == DimId::ZERO || b == DimId::ZERO {
            return DimId::ZERO;
        }
        if a == DimId::ONE {
            return b;
        }
        if b == DimId::ONE || a == b {
            return a;
        }
        let key = if a.0 <= b.0 { (a, b) } else { (b, a) };
        if let Some(&res) = self.and_memo.get(&key) {
            return res;
        }
        let na = self.nodes[a.0 as usize];
        let nb = self.nodes[b.0 as usize];
        let res = if na.lit == nb.lit {
            let l = self.meet(na.low, nb.low);
            let h = self.meet(na.high, nb.high);
            self.mk(na.lit, l, h)
        } else if na.lit < nb.lit {
            let l = self.meet(na.low, b);
            let h = self.meet(na.high, b);
            self.mk(na.lit, l, h)
        } else {
            let l = self.meet(a, nb.low);
            let h = self.meet(a, nb.high);
            self.mk(nb.lit, l, h)
        };
        self.and_memo.insert(key, res);
        res
    }

    /// Interval join `a ∨ b` in the free De Morgan algebra.
    pub fn join(&mut self, a: DimId, b: DimId) -> DimId {
        if a == DimId::ONE || b == DimId::ONE {
            return DimId::ONE;
        }
        if a == DimId::ZERO {
            return b;
        }
        if b == DimId::ZERO || a == b {
            return a;
        }
        let key = if a.0 <= b.0 { (a, b) } else { (b, a) };
        if let Some(&res) = self.or_memo.get(&key) {
            return res;
        }
        let na = self.nodes[a.0 as usize];
        let nb = self.nodes[b.0 as usize];
        let res = if na.lit == nb.lit {
            let l = self.join(na.low, nb.low);
            let h = self.join(na.high, nb.high);
            self.mk(na.lit, l, h)
        } else if na.lit < nb.lit {
            let l = self.join(na.low, b);
            let h = self.join(na.high, b);
            self.mk(na.lit, l, h)
        } else {
            let l = self.join(a, nb.low);
            let h = self.join(a, nb.high);
            self.mk(nb.lit, l, h)
        };
        self.or_memo.insert(key, res);
        res
    }

    /// Involutive De Morgan reversal `~a`.
    /// Uses monotonicity `f = low ∨ (L ∧ high) => ~f = ~low ∧ (flip(L) ∨ ~high)`.
    pub fn rev(&mut self, a: DimId) -> DimId {
        if a == DimId::ZERO {
            return DimId::ONE;
        }
        if a == DimId::ONE {
            return DimId::ZERO;
        }
        if let Some(&r) = self.rev_memo.get(&a) {
            return r;
        }
        let n = self.nodes[a.0 as usize];
        let rl = self.rev(n.low);
        let rh = self.rev(n.high);
        let flit = self.mk(n.lit ^ 1, DimId::ZERO, DimId::ONE);
        let rhs = self.join(flit, rh);
        let res = self.meet(rl, rhs);
        self.rev_memo.insert(a, res);
        res
    }

    pub fn intern_sub(&mut self, imgs: Vec<DimId>) -> DimSubId {
        if let Some(&id) = self.sub_intern.get(&imgs) {
            return id;
        }
        let id = DimSubId(self.subs.len() as u32);
        self.sub_intern.insert(imgs.clone(), id);
        self.subs.push(imgs);
        id
    }

    pub fn identity_sub(&mut self, arity: usize) -> DimSubId {
        let mut v = Vec::with_capacity(arity);
        for i in 0..arity {
            v.push(self.var(i as u16));
        }
        self.intern_sub(v)
    }

    pub fn sub_slice(&self, sid: DimSubId) -> &[DimId] {
        &self.subs[sid.0 as usize]
    }

    /// Simultaneous parallel substitution `a[σ]`.
    pub fn subst(&mut self, a: DimId, sid: DimSubId) -> DimId {
        if a == DimId::ZERO || a == DimId::ONE || sid == DimSubId::EMPTY {
            return a;
        }
        if let Some(&res) = self.subst_memo.get(&(a, sid)) {
            return res;
        }
        let n = self.nodes[a.0 as usize];
        let v = (n.lit >> 1) as usize;
        let img = if v < self.subs[sid.0 as usize].len() {
            self.subs[sid.0 as usize][v]
        } else {
            self.var(v as u16)
        };
        let s_lit = if (n.lit & 1) == 0 { img } else { self.rev(img) };
        let sl = self.subst(n.low, sid);
        let sh = self.subst(n.high, sid);
        let rhs = self.meet(s_lit, sh);
        let res = self.join(sl, rhs);
        self.subst_memo.insert((a, sid), res);
        res
    }

    /// Compose `τ ∘ σ`: apply `τ` to each image of `σ`.
    pub fn compose_sub(&mut self, sigma: DimSubId, tau: DimSubId) -> DimSubId {
        let len = self.subs[sigma.0 as usize].len();
        let mut out = Vec::with_capacity(len);
        for k in 0..len {
            let img = self.subs[sigma.0 as usize][k];
            out.push(self.subst(img, tau));
        }
        self.intern_sub(out)
    }
}

// ============================================================================
// 2. Canonical Downward-Closed Ternary Decision Diagram Store (`CofArena`)
// ============================================================================

/// Interned downward-closed face / cofibration classifier over `{0, 1, *}^d`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct CofId(pub u32);

impl CofId {
    /// Empty subcomplex (`⊥`, inconsistent face).
    pub const BOT: Self = Self(0);
    /// Full cube (`⊤`, unrestricted generic face).
    pub const TOP: Self = Self(1);
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct CofNode {
    var: u16,
    on0: CofId,
    on1: CofId,
    on_free: CofId,
}

/// Canonical TDD store generalizing `Obend.Core.Cubical2LTT.FaceIdeal4` to arbitrary `d`.
#[derive(Default)]
pub struct CofArena {
    nodes: Vec<CofNode>,
    intern: HashMap<CofNode, CofId>,
    meet_memo: HashMap<(CofId, CofId), CofId>,
    join_memo: HashMap<(CofId, CofId), CofId>,
    eq0_memo: HashMap<DimId, CofId>,
    eq1_memo: HashMap<DimId, CofId>,
    pull_memo: HashMap<(CofId, DimSubId), CofId>,
}

impl CofArena {
    pub fn new() -> Self {
        Self {
            nodes: vec![
                CofNode {
                    var: u16::MAX,
                    on0: CofId::BOT,
                    on1: CofId::BOT,
                    on_free: CofId::BOT,
                },
                CofNode {
                    var: u16::MAX,
                    on0: CofId::TOP,
                    on1: CofId::TOP,
                    on_free: CofId::TOP,
                },
            ],
            ..Self::default()
        }
    }

    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    fn mk(&mut self, var: u16, on0: CofId, on1: CofId, on_free: CofId) -> CofId {
        let c0 = self.join(on0, on_free);
        let c1 = self.join(on1, on_free);
        if c0 == c1 && c1 == on_free {
            return on_free;
        }
        let n = CofNode {
            var,
            on0: c0,
            on1: c1,
            on_free,
        };
        if let Some(&id) = self.intern.get(&n) {
            return id;
        }
        let id = CofId(self.nodes.len() as u32);
        self.nodes.push(n);
        self.intern.insert(n, id);
        id
    }

    pub fn dim_eq0(&mut self, v: u16) -> CofId {
        self.mk(v, CofId::TOP, CofId::BOT, CofId::BOT)
    }

    pub fn dim_eq1(&mut self, v: u16) -> CofId {
        self.mk(v, CofId::BOT, CofId::TOP, CofId::BOT)
    }

    pub fn meet(&mut self, a: CofId, b: CofId) -> CofId {
        if a == CofId::BOT || b == CofId::BOT {
            return CofId::BOT;
        }
        if a == CofId::TOP {
            return b;
        }
        if b == CofId::TOP || a == b {
            return a;
        }
        let key = if a.0 <= b.0 { (a, b) } else { (b, a) };
        if let Some(&res) = self.meet_memo.get(&key) {
            return res;
        }
        let na = self.nodes[a.0 as usize];
        let nb = self.nodes[b.0 as usize];
        let res = if na.var == nb.var {
            let c0 = self.meet(na.on0, nb.on0);
            let c1 = self.meet(na.on1, nb.on1);
            let cf = self.meet(na.on_free, nb.on_free);
            self.mk(na.var, c0, c1, cf)
        } else if na.var < nb.var {
            let c0 = self.meet(na.on0, b);
            let c1 = self.meet(na.on1, b);
            let cf = self.meet(na.on_free, b);
            self.mk(na.var, c0, c1, cf)
        } else {
            let c0 = self.meet(a, nb.on0);
            let c1 = self.meet(a, nb.on1);
            let cf = self.meet(a, nb.on_free);
            self.mk(nb.var, c0, c1, cf)
        };
        self.meet_memo.insert(key, res);
        res
    }

    pub fn join(&mut self, a: CofId, b: CofId) -> CofId {
        if a == CofId::TOP || b == CofId::TOP {
            return CofId::TOP;
        }
        if a == CofId::BOT {
            return b;
        }
        if b == CofId::BOT || a == b {
            return a;
        }
        let key = if a.0 <= b.0 { (a, b) } else { (b, a) };
        if let Some(&res) = self.join_memo.get(&key) {
            return res;
        }
        let na = self.nodes[a.0 as usize];
        let nb = self.nodes[b.0 as usize];
        let res = if na.var == nb.var {
            let c0 = self.join(na.on0, nb.on0);
            let c1 = self.join(na.on1, nb.on1);
            let cf = self.join(na.on_free, nb.on_free);
            self.mk(na.var, c0, c1, cf)
        } else if na.var < nb.var {
            let c0 = self.join(na.on0, b);
            let c1 = self.join(na.on1, b);
            let cf = self.join(na.on_free, b);
            self.mk(na.var, c0, c1, cf)
        } else {
            let c0 = self.join(a, nb.on0);
            let c1 = self.join(a, nb.on1);
            let cf = self.join(a, nb.on_free);
            self.mk(nb.var, c0, c1, cf)
        };
        self.join_memo.insert(key, res);
        res
    }

    /// True iff `locus ⊆ guard` (`locus` entails `guard`, e.g. `i=0` entails `i=0 ∨ j=1`).
    #[inline]
    pub fn entails(&mut self, locus: CofId, guard: CofId) -> bool {
        self.meet(locus, guard) == locus
    }

    /// Exact De Morgan connection endpoint compiler `E_0(r)` ("`r` is forced to `0`").
    pub fn eq0(&mut self, r: DimId, dims: &DimArena) -> CofId {
        if r == DimId::ZERO {
            return CofId::TOP;
        }
        if r == DimId::ONE {
            return CofId::BOT;
        }
        if let Some(&c) = self.eq0_memo.get(&r) {
            return c;
        }
        let n = dims.nodes[r.0 as usize];
        let v = (n.lit >> 1) as u16;
        let lit_eq0 = if (n.lit & 1) == 0 {
            self.dim_eq0(v)
        } else {
            self.dim_eq1(v)
        };
        // `r = low ∨ (L ∧ high)` => `E_0(r) = E_0(low) ∧ (E_0(L) ∨ E_0(high))`!
        let e_low = self.eq0(n.low, dims);
        let e_high = self.eq0(n.high, dims);
        let rhs = self.join(lit_eq0, e_high);
        let res = self.meet(e_low, rhs);
        self.eq0_memo.insert(r, res);
        res
    }

    /// Exact De Morgan connection endpoint compiler `E_1(r)` ("`r` is forced to `1`").
    pub fn eq1(&mut self, r: DimId, dims: &DimArena) -> CofId {
        if r == DimId::ZERO {
            return CofId::BOT;
        }
        if r == DimId::ONE {
            return CofId::TOP;
        }
        if let Some(&c) = self.eq1_memo.get(&r) {
            return c;
        }
        let n = dims.nodes[r.0 as usize];
        let v = (n.lit >> 1) as u16;
        let lit_eq1 = if (n.lit & 1) == 0 {
            self.dim_eq1(v)
        } else {
            self.dim_eq0(v)
        };
        // `r = low ∨ (L ∧ high)` => `E_1(r) = E_1(low) ∨ (E_1(L) ∧ E_1(high))`!
        let e_low = self.eq1(n.low, dims);
        let e_high = self.eq1(n.high, dims);
        let rhs = self.meet(lit_eq1, e_high);
        let res = self.join(e_low, rhs);
        self.eq1_memo.insert(r, res);
        res
    }

    /// Pull back a cofibration `φ` along a parallel dimension substitution `σ`.
    pub fn pullback(&mut self, phi: CofId, sid: DimSubId, dims: &mut DimArena) -> CofId {
        if phi == CofId::BOT || phi == CofId::TOP || sid == DimSubId::EMPTY {
            return phi;
        }
        if let Some(&res) = self.pull_memo.get(&(phi, sid)) {
            return res;
        }
        let n = self.nodes[phi.0 as usize];
        let v = n.var as usize;
        let s = if v < dims.sub_slice(sid).len() {
            dims.sub_slice(sid)[v]
        } else {
            dims.var(n.var)
        };
        let c0 = self.eq0(s, dims);
        let c1 = self.eq1(s, dims);
        let p0 = self.pullback(n.on0, sid, dims);
        let p1 = self.pullback(n.on1, sid, dims);
        let pf = self.pullback(n.on_free, sid, dims);
        let b0 = self.meet(c0, p0);
        let b1 = self.meet(c1, p1);
        let b01 = self.join(b0, b1);
        let res = self.join(b01, pf);
        self.pull_memo.insert((phi, sid), res);
        res
    }

    /// Left-adjoint existential projection `∃_{v ∉ keep_mask} locus`:
    /// computes the strongest locus supported solely on `keep_mask` containing `locus`,
    /// enabling sound cross-wall memoisation (`gum` duplicate-wall sharing).
    pub fn project_support(&mut self, locus: CofId, keep_mask: u64) -> CofId {
        if locus == CofId::BOT || locus == CofId::TOP {
            return locus;
        }
        let n = self.nodes[locus.0 as usize];
        let p0 = self.project_support(n.on0, keep_mask);
        let p1 = self.project_support(n.on1, keep_mask);
        let pf = self.project_support(n.on_free, keep_mask);
        if n.var < 64 && ((keep_mask >> n.var) & 1) == 0 {
            let u01 = self.join(p0, p1);
            self.join(u01, pf)
        } else {
            self.mk(n.var, p0, p1, pf)
        }
    }
}

// ============================================================================
// 3. Hash-Consed Cubical Value DAG & Memoised Kan Normaliser (`CubicalEngine`)
// ============================================================================

/// Interned cubical semantic value in [`CubicalEngine`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ValId(pub u32);

/// Ground/HIT type tag driving Kan `hcomp` and `transp` dispatch.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum CubicalType {
    Int,
    S1,
    SuspS1, // S²
    SuspS2, // S³
    JoinS1S1,
}

/// Guarded wall `(φ_in_outer_scope, body_val_with_extra_comp_axis)` inside an `hcomp` box:
/// `body` lives in dimension scope `0 ..= comp_var`, where axis `comp_var` is the `0 -> 1`
/// composition direction (`u(0) == cap` on `guard`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Wall {
    pub guard: CofId,
    pub body: ValId,
}

/// Canonical hash-consed cubical value node.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum ValNode {
    /// Signed integer literal (`ℤ`).
    Int(i64),
    /// `S¹`: `base`.
    S1Base,
    /// `S¹`: `loop(r)` (`r == ZERO` or `r == ONE` reduces canonically to `S1Base`!).
    S1Loop(DimId),
    /// `Susp A`: `north` (`level = 2` for `S²`, `3` for `S³`).
    SuspNorth(u8),
    /// `Susp A`: `south`.
    SuspSouth(u8),
    /// `Susp A`: `merid(a, r)` (`r == ZERO -> north`, `r == ONE -> south`).
    SuspMerid(u8, ValId, DimId),
    /// `S¹ ∗ S¹`: `inl(x)`.
    JoinInl(ValId),
    /// `S¹ ∗ S¹`: `inr(y)`.
    JoinInr(ValId),
    /// `S¹ ∗ S¹`: `push(x, y, r)` (`r == ZERO -> inl(x)`, `r == ONE -> inr(y)`).
    JoinPush(ValId, ValId, DimId),
    /// Open formal `hcomp` lid in HIT/type `ty` along bound composition axis `comp_var`
    /// (`walls` sorted and pruned to active guards).
    HComp {
        ty: CubicalType,
        comp_var: u16,
        walls: Vec<Wall>,
        cap: ValId,
    },
}

/// Telemetry counters proving database-style DAG sharing vs. unmemoised tree unfolding.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct EngineStats {
    pub reindex_calls: u64,
    pub reindex_memo_hits: u64,
    pub reindex_support_skips: u64,
    pub hcomp_evals: u64,
    pub hcomp_wall_hits: u64,
    pub transp_calls: u64,
    pub transp_memo_hits: u64,
}

/// Sharing-graph cubical evaluator with memoised reindexing, support projection, and
/// homotopy-group degree/winding transport (`ΩS¹ → ℤ`, `Ω²S² → ΩS¹`, `Ω³S³ → ℤ`).
pub struct CubicalEngine {
    pub dims: DimArena,
    pub cofs: CofArena,
    vals: Vec<ValNode>,
    val_intern: HashMap<ValNode, ValId>,
    val_support: Vec<u64>,
    reindex_memo: HashMap<(ValId, DimSubId, CofId), ValId>,
    winding_memo: HashMap<(ValId, u16, i64), i64>,
    hopf2_memo: HashMap<(ValId, u16, ValId), ValId>,
    deg3_memo: HashMap<(ValId, u16, u16, u16), i64>,
    pub stats: EngineStats,
}

impl Default for CubicalEngine {
    fn default() -> Self {
        Self::new()
    }
}

impl CubicalEngine {
    pub fn new() -> Self {
        Self {
            dims: DimArena::new(),
            cofs: CofArena::new(),
            vals: Vec::new(),
            val_intern: HashMap::new(),
            val_support: Vec::new(),
            reindex_memo: HashMap::new(),
            winding_memo: HashMap::new(),
            hopf2_memo: HashMap::new(),
            deg3_memo: HashMap::new(),
            stats: EngineStats::default(),
        }
    }

    pub fn value_count(&self) -> usize {
        self.vals.len()
    }

    pub fn node(&self, v: ValId) -> &ValNode {
        &self.vals[v.0 as usize]
    }

    pub fn support_mask(&self, v: ValId) -> u64 {
        self.val_support[v.0 as usize]
    }

    fn intern_raw(&mut self, node: ValNode, mask: u64) -> ValId {
        if let Some(&id) = self.val_intern.get(&node) {
            return id;
        }
        let id = ValId(self.vals.len() as u32);
        self.vals.push(node.clone());
        self.val_support.push(mask);
        self.val_intern.insert(node, id);
        id
    }

    pub fn mk_int(&mut self, k: i64) -> ValId {
        self.intern_raw(ValNode::Int(k), 0)
    }

    pub fn mk_s1_base(&mut self) -> ValId {
        self.intern_raw(ValNode::S1Base, 0)
    }

    /// Smart constructor for `loop(r) : S¹` enforcing `loop(0) = base` and `loop(1) = base`.
    pub fn mk_s1_loop(&mut self, r: DimId) -> ValId {
        if r == DimId::ZERO || r == DimId::ONE {
            return self.mk_s1_base();
        }
        let m = self.dims.support_mask(r);
        self.intern_raw(ValNode::S1Loop(r), m)
    }

    pub fn mk_susp_north(&mut self, level: u8) -> ValId {
        self.intern_raw(ValNode::SuspNorth(level), 0)
    }

    pub fn mk_susp_south(&mut self, level: u8) -> ValId {
        self.intern_raw(ValNode::SuspSouth(level), 0)
    }

    /// Smart constructor for `merid(a, r) : Susp A` enforcing endpoint β-laws
    /// `merid(a, 0) = north` and `merid(a, 1) = south`.
    pub fn mk_susp_merid(&mut self, level: u8, a: ValId, r: DimId) -> ValId {
        if r == DimId::ZERO {
            return self.mk_susp_north(level);
        }
        if r == DimId::ONE {
            return self.mk_susp_south(level);
        }
        let m = self.val_support[a.0 as usize] | self.dims.support_mask(r);
        self.intern_raw(ValNode::SuspMerid(level, a, r), m)
    }

    pub fn mk_join_inl(&mut self, x: ValId) -> ValId {
        let m = self.val_support[x.0 as usize];
        self.intern_raw(ValNode::JoinInl(x), m)
    }

    pub fn mk_join_inr(&mut self, y: ValId) -> ValId {
        let m = self.val_support[y.0 as usize];
        self.intern_raw(ValNode::JoinInr(y), m)
    }

    pub fn mk_join_push(&mut self, x: ValId, y: ValId, r: DimId) -> ValId {
        if r == DimId::ZERO {
            return self.mk_join_inl(x);
        }
        if r == DimId::ONE {
            return self.mk_join_inr(y);
        }
        let m = self.val_support[x.0 as usize]
            | self.val_support[y.0 as usize]
            | self.dims.support_mask(r);
        self.intern_raw(ValNode::JoinPush(x, y, r), m)
    }

    /// Evaluate `hcomp_ty [walls] cap` at `locus` (`comp_var` is bound inside each wall's `body`!):
    /// - If `locus` entails any wall's `guard`, fires the Kan total-face β-rule
    ///   immediately (`body[comp_var := 1]`)!
    /// - If every non-`BOT` wall body is independent of `comp_var` and equals `cap` (constant
    ///   box on a strict `0`-type `Int`), collapses to `cap`; on HITs (`S¹`, `S²`, `S³`),
    ///   retains canonical formal `HComp` with `BOT` walls pruned!
    pub fn mk_hcomp(
        &mut self,
        ty: CubicalType,
        comp_var: u16,
        walls: Vec<Wall>,
        cap: ValId,
        locus: CofId,
    ) -> ValId {
        self.stats.hcomp_evals += 1;
        // 1. Kan total-face β-rule: if `locus ⊆ w.guard`, return `w.body[comp_var := 1]`!
        for w in &walls {
            if w.guard != CofId::BOT && self.cofs.entails(locus, w.guard) {
                self.stats.hcomp_wall_hits += 1;
                return self.subst_single_dim(w.body, comp_var, DimId::ONE, locus);
            }
        }

        // 2. Prune impossible (`BOT`) walls and canonicalize:
        let mut clean = Vec::with_capacity(walls.len());
        let mut mask = self.val_support[cap.0 as usize];
        let comp_bit = if comp_var < 64 {
            1u64 << comp_var
        } else {
            0
        };
        for w in walls {
            if w.guard == CofId::BOT {
                continue;
            }
            // Note: `comp_var` is bound in `w.body`, so remove `comp_bit` from outer support!
            mask |= self.val_support[w.body.0 as usize] & !comp_bit;
            // Also include variables mentioned in `w.guard`:
            mask |= self.cof_support_mask(w.guard);
            clean.push(w);
        }

        if clean.is_empty() && ty == CubicalType::Int {
            return cap;
        }
        // Strict `ℤ` (`0`-type): all connected paths in `ℤ` are constant, so `hcomp_ℤ` is `cap`!
        if ty == CubicalType::Int {
            return cap;
        }

        self.intern_raw(
            ValNode::HComp {
                ty,
                comp_var,
                walls: clean,
                cap,
            },
            mask,
        )
    }

    fn cof_support_mask(&self, c: CofId) -> u64 {
        if c == CofId::BOT || c == CofId::TOP {
            return 0;
        }
        let n = self.cofs.nodes[c.0 as usize];
        let bit = if n.var < 64 { 1u64 << n.var } else { 0 };
        bit | self.cof_support_mask(n.on0)
            | self.cof_support_mask(n.on1)
            | self.cof_support_mask(n.on_free)
    }

    /// Substitute a single dimension `var := target` inside `val` under `locus`.
    pub fn subst_single_dim(
        &mut self,
        val: ValId,
        var: u16,
        target: DimId,
        locus: CofId,
    ) -> ValId {
        let supp = self.val_support[val.0 as usize];
        if var < 64 && ((supp >> var) & 1) == 0 {
            self.stats.reindex_support_skips += 1;
            return val;
        }
        let len = (var as usize) + 1;
        let mut imgs = Vec::with_capacity(len);
        for k in 0..len {
            if k == var as usize {
                imgs.push(target);
            } else {
                imgs.push(self.dims.var(k as u16));
            }
        }
        let sid = self.dims.intern_sub(imgs);
        self.reindex(val, sid, locus)
    }

    /// **Memoised Support-Projected Reindexing (`val[σ]` at `locus`):**
    /// - Skips immediately in `O(1)` if `val`'s support is untouched by `σ`;
    /// - Projects both `σ` and `locus` onto `val`'s true dimension support `supp`,
    ///   so two walls arriving at the same sub-cube in different restriction orders or
    ///   under irrelevant outer face guards hit the **exact same `(ValId, DimSubId, CofId)`**!
    pub fn reindex(&mut self, val: ValId, sid: DimSubId, locus: CofId) -> ValId {
        self.stats.reindex_calls += 1;
        let supp = self.val_support[val.0 as usize];
        if supp == 0 {
            self.stats.reindex_support_skips += 1;
            return val;
        }

        // Canonicalize `sid` onto `supp` (fixing unused slots `v ∉ supp` to identity `var(v)`
        // and trimming trailing identity entries) + project `locus` onto target support!
        let (canon_sid, target_supp) = self.project_sub_to_support(sid, supp);
        if canon_sid == DimSubId::EMPTY {
            self.stats.reindex_support_skips += 1;
            return val;
        }
        let proj_locus = self.cofs.project_support(locus, target_supp);
        let key = (val, canon_sid, proj_locus);
        if let Some(&cached) = self.reindex_memo.get(&key) {
            self.stats.reindex_memo_hits += 1;
            return cached;
        }

        let res = match self.vals[val.0 as usize].clone() {
            ValNode::Int(_)
            | ValNode::S1Base
            | ValNode::SuspNorth(_)
            | ValNode::SuspSouth(_) => val,
            ValNode::S1Loop(r) => {
                let r2 = self.dims.subst(r, canon_sid);
                let r2 = self.simplify_dim_on_locus(r2, proj_locus);
                self.mk_s1_loop(r2)
            }
            ValNode::SuspMerid(lv, a, r) => {
                let a2 = self.reindex(a, canon_sid, proj_locus);
                let r2 = self.dims.subst(r, canon_sid);
                let r2 = self.simplify_dim_on_locus(r2, proj_locus);
                self.mk_susp_merid(lv, a2, r2)
            }
            ValNode::JoinInl(x) => {
                let x2 = self.reindex(x, canon_sid, proj_locus);
                self.mk_join_inl(x2)
            }
            ValNode::JoinInr(y) => {
                let y2 = self.reindex(y, canon_sid, proj_locus);
                self.mk_join_inr(y2)
            }
            ValNode::JoinPush(x, y, r) => {
                let x2 = self.reindex(x, canon_sid, proj_locus);
                let y2 = self.reindex(y, canon_sid, proj_locus);
                let r2 = self.dims.subst(r, canon_sid);
                let r2 = self.simplify_dim_on_locus(r2, proj_locus);
                self.mk_join_push(x2, y2, r2)
            }
            ValNode::HComp {
                ty,
                comp_var,
                walls,
                cap,
            } => {
                // Choose a fresh bound composition axis `fresh_comp` above `target_supp`
                // so capture of `comp_var` by `canon_sid` is impossible!
                let max_target = if target_supp == 0 {
                    0
                } else {
                    (64 - target_supp.leading_zeros()) as u16
                };
                let fresh_comp = comp_var.max(max_target);
                let fresh_dim = self.dims.var(fresh_comp);

                // Lift `canon_sid` with `comp_var := fresh_dim`:
                let lifted_sid = self.extend_sub_at(canon_sid, comp_var, fresh_dim);

                // First pull back all wall guards and check if `proj_locus` already entails one!
                let mut pulled_guards = Vec::with_capacity(walls.len());
                for w in &walls {
                    let g2 = self.cofs.pullback(w.guard, canon_sid, &mut self.dims);
                    if g2 != CofId::BOT && self.cofs.entails(proj_locus, g2) {
                        self.stats.hcomp_wall_hits += 1;
                        let at1_sid = self.extend_sub_at(canon_sid, comp_var, DimId::ONE);
                        let ans = self.reindex(w.body, at1_sid, proj_locus);
                        self.reindex_memo.insert(key, ans);
                        return ans;
                    }
                    pulled_guards.push((g2, w.body));
                }

                let cap2 = self.reindex(cap, canon_sid, proj_locus);
                let mut walls2 = Vec::with_capacity(pulled_guards.len());
                for (g2, body) in pulled_guards {
                    if g2 == CofId::BOT {
                        continue;
                    }
                    // Evaluate wall body under narrowed locus `proj_locus ∧ g2`!
                    let wall_locus = self.cofs.meet(proj_locus, g2);
                    let body2 = self.reindex(body, lifted_sid, wall_locus);
                    walls2.push(Wall {
                        guard: g2,
                        body: body2,
                    });
                }
                self.mk_hcomp(ty, fresh_comp, walls2, cap2, proj_locus)
            }
        };

        self.reindex_memo.insert(key, res);
        res
    }

    fn simplify_dim_on_locus(&mut self, r: DimId, locus: CofId) -> DimId {
        if r == DimId::ZERO || r == DimId::ONE || locus == CofId::TOP || locus == CofId::BOT {
            return r;
        }
        let c0 = self.cofs.eq0(r, &self.dims);
        if self.cofs.entails(locus, c0) {
            return DimId::ZERO;
        }
        let c1 = self.cofs.eq1(r, &self.dims);
        if self.cofs.entails(locus, c1) {
            return DimId::ONE;
        }
        r
    }

    fn project_sub_to_support(&mut self, sid: DimSubId, supp: u64) -> (DimSubId, u64) {
        if sid == DimSubId::EMPTY || supp == 0 {
            return (DimSubId::EMPTY, 0);
        }
        let raw_len = self.dims.sub_slice(sid).len();
        let max_v = (64 - supp.leading_zeros()) as usize;
        let mut imgs = Vec::with_capacity(max_v);
        let mut any_non_id = false;
        let mut target_supp = 0u64;
        for v in 0..max_v {
            let id_v = self.dims.var(v as u16);
            if ((supp >> v) & 1) != 0 {
                let img = if v < raw_len {
                    self.dims.sub_slice(sid)[v]
                } else {
                    id_v
                };
                if img != id_v {
                    any_non_id = true;
                }
                target_supp |= self.dims.support_mask(img);
                imgs.push(img);
            } else {
                imgs.push(id_v);
            }
        }
        if !any_non_id {
            return (DimSubId::EMPTY, supp);
        }
        while let Some(&last) = imgs.last() {
            let idx = imgs.len() - 1;
            if last == self.dims.var(idx as u16) {
                imgs.pop();
            } else {
                break;
            }
        }
        (self.dims.intern_sub(imgs), target_supp)
    }

    fn extend_sub_at(&mut self, sid: DimSubId, var: u16, replacement: DimId) -> DimSubId {
        let cur_len = self.dims.sub_slice(sid).len();
        let need = cur_len.max((var as usize) + 1);
        let mut imgs = Vec::with_capacity(need);
        for k in 0..need {
            if k == var as usize {
                imgs.push(replacement);
            } else if k < cur_len {
                imgs.push(self.dims.sub_slice(sid)[k]);
            } else {
                imgs.push(self.dims.var(k as u16));
            }
        }
        self.dims.intern_sub(imgs)
    }

    // ========================================================================
    // Standard Cubical Path & Homotopy Constructions (`inv`, `comp`, `σ`, `⌣`)
    // ========================================================================

    /// Cubical path reversal `p⁻¹(i)` along axis `path_var` (`p[path_var := ~path_var]`).
    pub fn path_inv(&mut self, p: ValId, path_var: u16) -> ValId {
        let nr = self.dims.not_var(path_var);
        self.subst_single_dim(p, path_var, nr, CofId::TOP)
    }

    /// Binary cubical path composition `(p · q)(path_var)` in `ty` using `comp_var`
    /// (`Obend.Core.Cubical2LTT.KanCarrier.compHom`):
    /// `hcomp_ty [path_var = 0 ↦ p(0), path_var = 1 ↦ q(comp_var)] (p(path_var))`!
    pub fn path_comp(
        &mut self,
        ty: CubicalType,
        p: ValId,
        q: ValId,
        path_var: u16,
        comp_var: u16,
    ) -> ValId {
        assert_ne!(path_var, comp_var);
        let p0 = self.subst_single_dim(p, path_var, DimId::ZERO, CofId::TOP);
        let cv = self.dims.var(comp_var);
        let q_comp = self.subst_single_dim(q, path_var, cv, CofId::TOP);
        let g0 = self.cofs.dim_eq0(path_var);
        let g1 = self.cofs.dim_eq1(path_var);
        let walls = vec![
            Wall {
                guard: g0,
                body: p0,
            },
            Wall {
                guard: g1,
                body: q_comp,
            },
        ];
        self.mk_hcomp(ty, comp_var, walls, p, CofId::TOP)
    }

    /// Canonical suspension loop `σ(x)(path_var) = (merid(x) · merid(⋆)⁻¹)(path_var)`
    /// (`Ljungström–Mörtberg` Def. 3.3):
    /// `hcomp_{Susp} [path_var = 0 ↦ north, path_var = 1 ↦ merid(⋆, ~comp_var)] (merid(x, path_var))`!
    pub fn susp_sigma(
        &mut self,
        level: u8,
        x: ValId,
        base_pt: ValId,
        path_var: u16,
        comp_var: u16,
    ) -> ValId {
        let ty = if level == 2 {
            CubicalType::SuspS1
        } else {
            CubicalType::SuspS2
        };
        let pv = self.dims.var(path_var);
        let ncv = self.dims.not_var(comp_var);
        let north = self.mk_susp_north(level);
        let cap = self.mk_susp_merid(level, x, pv);
        let right_wall = self.mk_susp_merid(level, base_pt, ncv);
        let g0 = self.cofs.dim_eq0(path_var);
        let g1 = self.cofs.dim_eq1(path_var);
        self.mk_hcomp(
            ty,
            comp_var,
            vec![
                Wall {
                    guard: g0,
                    body: north,
                },
                Wall {
                    guard: g1,
                    body: right_wall,
                },
            ],
            cap,
            CofId::TOP,
        )
    }

    /// Sphere smash/cup multiplication `⌣ : S¹ × S¹ → S²` (`Ljungström–Mörtberg` §6.3, p. 28):
    /// - `base ⌣ y = north`
    /// - `(loop r) ⌣ y = σ_{S²}(y)(r)`!
    pub fn cup_s1_s1(&mut self, x: ValId, y: ValId, comp_var: u16) -> ValId {
        match self.vals[x.0 as usize].clone() {
            ValNode::S1Base => self.mk_susp_north(2),
            ValNode::S1Loop(r) => {
                // Evaluate `σ_{S²}(y)(tmp)` on fresh axis `comp_var + 1`, then substitute `tmp := r`!
                let tmp = comp_var + 1;
                let s1_base = self.mk_s1_base();
                let sig = self.susp_sigma(2, y, s1_base, tmp, comp_var);
                self.subst_single_dim(sig, tmp, r, CofId::TOP)
            }
            ValNode::HComp {
                comp_var: c_in,
                walls,
                cap,
                ..
            } => {
                let cap_cup = self.cup_s1_s1(cap, y, comp_var);
                let mut w_out = Vec::with_capacity(walls.len());
                for w in walls {
                    let b_cup = self.cup_s1_s1(w.body, y, comp_var);
                    w_out.push(Wall {
                        guard: w.guard,
                        body: b_cup,
                    });
                }
                self.mk_hcomp(CubicalType::SuspS1, c_in, w_out, cap_cup, CofId::TOP)
            }
            _ => unreachable!("cup_s1_s1 expects x : S¹"),
        }
    }

    /// Join loop `ℓ(x, y)(path_var) : Ω(S¹ ∗ S¹)` (`Ljungström–Mörtberg` §6.2, p. 27):
    /// `ℓ(x, y) = (push(⋆, ⋆) · push(x, ⋆)⁻¹) · (push(x, y) · push(⋆, y)⁻¹)`.
    pub fn join_torus_loop(
        &mut self,
        x: ValId,
        y: ValId,
        path_var: u16,
        comp_base: u16,
    ) -> ValId {
        let base = self.mk_s1_base();
        let pv = self.dims.var(path_var);
        let npv = self.dims.not_var(path_var);

        let p_bb = self.mk_join_push(base, base, pv);
        let p_xb_inv = self.mk_join_push(x, base, npv);
        let p_xy = self.mk_join_push(x, y, pv);
        let p_by_inv = self.mk_join_push(base, y, npv);

        let left = self.path_comp(CubicalType::JoinS1S1, p_bb, p_xb_inv, path_var, comp_base);
        let right = self.path_comp(
            CubicalType::JoinS1S1,
            p_xy,
            p_by_inv,
            path_var,
            comp_base + 1,
        );
        self.path_comp(CubicalType::JoinS1S1, left, right, path_var, comp_base + 2)
    }

    /// Ljungström–Mörtberg's `η₃-fun : S¹ ∗ S¹ → S³` (§6.3, p. 29):
    /// - `η₃(inl x) = north₃`
    /// - `η₃(inr y) = north₃`
    /// - `η₃(push(x, y, r)) = (σ₃(x ⌣ y)⁻¹ · σ₃(x ⌣ y)⁻¹)(r)`!
    pub fn apply_eta3(&mut self, pt: ValId, scratch_base: u16) -> ValId {
        match self.vals[pt.0 as usize].clone() {
            ValNode::JoinInl(_) | ValNode::JoinInr(_) => self.mk_susp_north(3),
            ValNode::JoinPush(x, y, r) => {
                let xy = self.cup_s1_s1(x, y, scratch_base);
                let north2 = self.mk_susp_north(2);
                let path_v = scratch_base + 2;
                let sig = self.susp_sigma(3, xy, north2, path_v, scratch_base + 3);
                let sig_inv = self.path_inv(sig, path_v);
                let doubled = self.path_comp(
                    CubicalType::SuspS2,
                    sig_inv,
                    sig_inv,
                    path_v,
                    scratch_base + 4,
                );
                self.subst_single_dim(doubled, path_v, r, CofId::TOP)
            }
            ValNode::HComp {
                comp_var,
                walls,
                cap,
                ..
            } => {
                // HIT eliminator clause on formal `hcomp` (`Vezzosi–Mörtberg–Abel` §4.3.2):
                // `η₃(hcomp [φ ↦ u] b) ↦ hcomp_{S³} [φ ↦ η₃(u)] (η₃(b))`!
                let cap_img = self.apply_eta3(cap, scratch_base);
                let mut w_img = Vec::with_capacity(walls.len());
                for w in walls {
                    let b_img = self.apply_eta3(w.body, scratch_base);
                    w_img.push(Wall {
                        guard: w.guard,
                        body: b_img,
                    });
                }
                self.mk_hcomp(CubicalType::SuspS2, comp_var, w_img, cap_img, CofId::TOP)
            }
            _ => unreachable!("apply_eta3 expects an element of S¹ ∗ S¹"),
        }
    }

    // ========================================================================
    // Memoised Kan Transport / Winding / Degree Evaluators (`f11`, `e2`, `ξ`)
    // ========================================================================

    /// **Arrow `f11` (`e₁ : ΩS¹ → ℤ`)**:
    /// Memoised Kan transport `transp (⟨path_var⟩ Helix(p)) 0 acc` along a 1-path `p : S¹`
    /// (`path_var : 0 -> 1`).
    pub fn winding_s1(&mut self, p: ValId, path_var: u16, acc: i64) -> i64 {
        self.stats.transp_calls += 1;
        if let Some(&ans) = self.winding_memo.get(&(p, path_var, acc)) {
            self.stats.transp_memo_hits += 1;
            return ans;
        }
        let ans = match self.vals[p.0 as usize].clone() {
            ValNode::S1Base => acc,
            ValNode::S1Loop(r) => {
                let r0 = self.dims.subst_d0_or_d1(r, path_var, false);
                let r1 = self.dims.subst_d0_or_d1(r, path_var, true);
                match (r0, r1) {
                    (DimId::ZERO, DimId::ONE) => acc + 1,
                    (DimId::ONE, DimId::ZERO) => acc - 1,
                    (a, b) if a == b => acc,
                    _ => panic!("open non-closed interval expression in winding_s1: {:?}", r),
                }
            }
            ValNode::HComp {
                comp_var,
                walls,
                cap,
                ..
            } => {
                // Transport along `H(path_var) = hcomp [φ(path_var) ↦ u(path_var, j)] b(path_var)`:
                // 1. At `path_var = 0`, inverse-transport along active wall `u(0, j)` (`j: 1 -> 0`);
                // 2. Transport along cap `b(path_var)` (`path_var: 0 -> 1`);
                // 3. At `path_var = 1`, forward-transport along active wall `u(1, j)` (`j: 0 -> 1`)!
                let loc0 = self.cofs.dim_eq0(path_var);
                let loc1 = self.cofs.dim_eq1(path_var);

                let mut cur = acc;
                for w in &walls {
                    if self.cofs.entails(loc0, w.guard) {
                        let w0 = self.subst_single_dim(w.body, path_var, DimId::ZERO, loc0);
                        let w0_inv = self.path_inv(w0, comp_var);
                        cur = self.winding_s1(w0_inv, comp_var, cur);
                        break;
                    }
                }
                cur = self.winding_s1(cap, path_var, cur);
                for w in &walls {
                    if self.cofs.entails(loc1, w.guard) {
                        let w1 = self.subst_single_dim(w.body, path_var, DimId::ONE, loc1);
                        cur = self.winding_s1(w1, comp_var, cur);
                        break;
                    }
                }
                cur
            }
            _ => unreachable!("winding_s1 expects p : S¹"),
        };
        self.winding_memo.insert((p, path_var, acc), ans);
        ans
    }

    /// **Arrow `f10` (`e₂ : Ω²S² → ΩS¹`)**:
    /// Transport `fiber_pt : S¹` along `p(path_var) : S² = Susp S¹` (`path_var : 0 -> 1`)
    /// in the Hopf fibration `H(north)=S¹, H(south)=S¹, H(merid x r) = ua(x +_{S¹} -)(r)`!
    /// Returns the transported point in `S¹` (living over remaining free dimensions, e.g. `j`).
    pub fn transport_hopf_s2(&mut self, p: ValId, path_var: u16, fiber_pt: ValId) -> ValId {
        self.stats.transp_calls += 1;
        if let Some(&ans) = self.hopf2_memo.get(&(p, path_var, fiber_pt)) {
            self.stats.transp_memo_hits += 1;
            return ans;
        }
        let ans = match self.vals[p.0 as usize].clone() {
            ValNode::SuspNorth(2) | ValNode::SuspSouth(2) => fiber_pt,
            ValNode::SuspMerid(2, x, r) => {
                let r0 = self.dims.subst_d0_or_d1(r, path_var, false);
                let r1 = self.dims.subst_d0_or_d1(r, path_var, true);
                let x_clean = self.subst_single_dim(x, path_var, DimId::ZERO, CofId::TOP);
                match (r0, r1) {
                    (DimId::ZERO, DimId::ONE) => self.s1_mul(x_clean, fiber_pt, path_var + 10),
                    (DimId::ONE, DimId::ZERO) => {
                        let x_inv = self.s1_inv(x_clean);
                        self.s1_mul(x_inv, fiber_pt, path_var + 10)
                    }
                    (a, b) if a == b => fiber_pt,
                    _ => panic!("open meridian interval in transport_hopf_s2"),
                }
            }
            ValNode::HComp {
                comp_var,
                walls,
                cap,
                ..
            } => {
                let loc0 = self.cofs.dim_eq0(path_var);
                let loc1 = self.cofs.dim_eq1(path_var);
                let mut cur = fiber_pt;
                for w in &walls {
                    if self.cofs.entails(loc0, w.guard) {
                        let w0 = self.subst_single_dim(w.body, path_var, DimId::ZERO, loc0);
                        let w0_inv = self.path_inv(w0, comp_var);
                        cur = self.transport_hopf_s2(w0_inv, comp_var, cur);
                        break;
                    }
                }
                cur = self.transport_hopf_s2(cap, path_var, cur);
                for w in &walls {
                    if self.cofs.entails(loc1, w.guard) {
                        let w1 = self.subst_single_dim(w.body, path_var, DimId::ONE, loc1);
                        cur = self.transport_hopf_s2(w1, comp_var, cur);
                        break;
                    }
                }
                cur
            }
            _ => unreachable!("transport_hopf_s2 expects p : S²"),
        };
        self.hopf2_memo.insert((p, path_var, fiber_pt), ans);
        ans
    }

    /// Circle H-space multiplication `μ : S¹ × S¹ → S¹` (`base + y = y`, `loop(r) + y = rot(y, r)`):
    pub fn s1_mul(&mut self, x: ValId, y: ValId, comp_var: u16) -> ValId {
        if y == self.mk_s1_base() {
            return x;
        }
        if x == self.mk_s1_base() {
            return y;
        }
        match (self.vals[x.0 as usize].clone(), self.vals[y.0 as usize].clone()) {
            (ValNode::S1Loop(rx), _) => {
                // `μ(loop rx, y)`: path in `rx` from `y` to `y` winding once around `loop`!
                // When `y = loop ry`, on the diagonal/square `(rx, ry)` this is `(loop rx · loop ry)`.
                if self.val_support[y.0 as usize] == self.dims.support_mask(rx) {
                    let pv = rx;
                    if let ValNode::S1Loop(ry) = self.vals[y.0 as usize]
                        && let Some(axis) = self.single_axis_of(rx)
                    {
                        let p1 = self.mk_s1_loop(pv);
                        let p2 = self.mk_s1_loop(ry);
                        return self.path_comp(CubicalType::S1, p1, p2, axis, comp_var);
                    }
                }
                unimplemented!(
                    "s1_mul on independent loop axes requires the 2D torus rotLoop filler (see HORSESHIT.md)"
                )
            }
            (
                ValNode::HComp {
                    comp_var: c_in,
                    walls,
                    cap,
                    ..
                },
                _,
            ) => {
                let cap_m = self.s1_mul(cap, y, comp_var);
                let walls_m = walls
                    .into_iter()
                    .map(|w| Wall {
                        guard: w.guard,
                        body: self.s1_mul(w.body, y, comp_var),
                    })
                    .collect();
                self.mk_hcomp(CubicalType::S1, c_in, walls_m, cap_m, CofId::TOP)
            }
            _ => unimplemented!("unsupported ValNode combination in s1_mul"),
        }
    }

    pub fn s1_inv(&mut self, x: ValId) -> ValId {
        match self.vals[x.0 as usize].clone() {
            ValNode::S1Base => x,
            ValNode::S1Loop(r) => {
                let nr = self.dims.rev(r);
                self.mk_s1_loop(nr)
            }
            ValNode::HComp {
                comp_var,
                walls,
                cap,
                ..
            } => {
                let cap_i = self.s1_inv(cap);
                let walls_i = walls
                    .into_iter()
                    .map(|w| Wall {
                        guard: w.guard,
                        body: self.s1_inv(w.body),
                    })
                    .collect();
                self.mk_hcomp(CubicalType::S1, comp_var, walls_i, cap_i, CofId::TOP)
            }
            _ => unreachable!("s1_inv expects S¹"),
        }
    }

    fn single_axis_of(&self, r: DimId) -> Option<u16> {
        let m = self.dims.support_mask(r);
        if m.count_ones() == 1 {
            Some(m.trailing_zeros() as u16)
        } else {
            None
        }
    }

    /// **Signed 3-Sphere Meridian Degree (`degree_s3 : Ω³S³ → ℤ`):**
    /// Computes the signed degree of a closed 3-cube `cube(v_i, v_j, v_k) : S³ = Susp S²`
    /// directly by summing signed `SuspMerid(3, z, r)` crossings along `v_k` together with
    /// active `v_k = 0` / `v_k = 1` `HComp`-wall contributions, delegating each 2-sphere
    /// meridian payload `z(v_i, v_j) : S²` to `degree_s2_surface` (`transport_hopf_s2` +
    /// `winding_s1`). Note: this is a direct degree-extraction function on `Susp S²` values,
    /// NOT a general `Glue`/universe `transp` reducer (see `HORSESHIT.md`).
    pub fn degree_s3(&mut self, cube: ValId, v_i: u16, v_j: u16, v_k: u16) -> i64 {
        self.stats.transp_calls += 1;
        if let Some(&d) = self.deg3_memo.get(&(cube, v_i, v_j, v_k)) {
            self.stats.transp_memo_hits += 1;
            return d;
        }
        let ans = match self.vals[cube.0 as usize].clone() {
            ValNode::SuspNorth(3) | ValNode::SuspSouth(3) => 0,
            ValNode::SuspMerid(3, z_s2, r) => {
                let r0 = self.dims.subst_d0_or_d1(r, v_k, false);
                let r1 = self.dims.subst_d0_or_d1(r, v_k, true);
                let z_clean = self.subst_single_dim(z_s2, v_k, DimId::ZERO, CofId::TOP);
                match (r0, r1) {
                    (DimId::ZERO, DimId::ONE) => self.degree_s2_surface(z_clean, v_i, v_j),
                    (DimId::ONE, DimId::ZERO) => -self.degree_s2_surface(z_clean, v_i, v_j),
                    (a, b) if a == b => 0,
                    _ => panic!("open meridian interval in degree_s3"),
                }
            }
            ValNode::HComp {
                comp_var,
                walls,
                cap,
                ..
            } => {
                let loc0 = self.cofs.dim_eq0(v_k);
                let loc1 = self.cofs.dim_eq1(v_k);
                let mut total = 0i64;
                for w in &walls {
                    if self.cofs.entails(loc0, w.guard) {
                        let w0 = self.subst_single_dim(w.body, v_k, DimId::ZERO, loc0);
                        let w0_inv = self.path_inv(w0, comp_var);
                        total += self.degree_s3(w0_inv, v_i, v_j, comp_var);
                        break;
                    }
                }
                total += self.degree_s3(cap, v_i, v_j, v_k);
                for w in &walls {
                    if self.cofs.entails(loc1, w.guard) {
                        let w1 = self.subst_single_dim(w.body, v_k, DimId::ONE, loc1);
                        total += self.degree_s3(w1, v_i, v_j, comp_var);
                        break;
                    }
                }
                total
            }
            _ => unreachable!("degree_s3 expects cube : S³"),
        };
        self.deg3_memo.insert((cube, v_i, v_j, v_k), ans);
        ans
    }

    /// Evaluate the 2-sphere degree of `surf(v_i, v_j) : S²` via `e₁ ∘ e₂`:
    /// first transport `base : S¹` along `v_i : 0 -> 1` in `Hopf₂`, then compute `winding_s1`
    /// along `v_j : 0 -> 1`!
    pub fn degree_s2_surface(&mut self, surf: ValId, v_i: u16, v_j: u16) -> i64 {
        let base = self.mk_s1_base();
        let loop_j = self.transport_hopf_s2(surf, v_i, base);
        self.winding_s1(loop_j, v_j, 0)
    }

    /// Construct and normalise Ljungström–Mörtberg's signed Brunerie term `β₃ = ξ(η₃ ∘ ℓ)`
    /// (`(i, j, k) ↦ η₃(ℓ(loop i, loop j)(k)) : Ω³S³`) to an `Int` value node (`-2`)!
    pub fn eval_signed_brunerie_beta3(&mut self) -> (ValId, i64) {
        let (v_i, v_j, v_k) = (0u16, 1u16, 2u16);
        let di = self.dims.var(v_i);
        let dj = self.dims.var(v_j);
        let loop_i = self.mk_s1_loop(di);
        let loop_j = self.mk_s1_loop(dj);
        let torus = self.join_torus_loop(loop_i, loop_j, v_k, 4);
        let s3_cube = self.apply_eta3(torus, 8);
        let beta = self.degree_s3(s3_cube, v_i, v_j, v_k);
        (self.mk_int(beta), beta)
    }
}

impl DimArena {
    /// Evaluate `r[var := 0]` or `r[var := 1]`.
    pub fn subst_d0_or_d1(&mut self, r: DimId, var: u16, is_one: bool) -> DimId {
        let len = (var as usize) + 1;
        let mut imgs = Vec::with_capacity(len);
        for k in 0..len {
            if k == var as usize {
                imgs.push(if is_one { DimId::ONE } else { DimId::ZERO });
            } else {
                imgs.push(self.var(k as u16));
            }
        }
        let sid = self.intern_sub(imgs);
        self.subst(r, sid)
    }
}

impl fmt::Debug for CubicalEngine {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "CubicalEngine(dims={}, cofs={}, vals={}, stats={:?})",
            self.dims.node_count(),
            self.cofs.node_count(),
            self.value_count(),
            self.stats
        )
    }
}
