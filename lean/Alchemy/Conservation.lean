/-
# Alchemy.Conservation

Standalone Lean 4 proofs for elementary MLL reduction, the Figure 7 leaf splice,
its inverse with selected cut sites, reversible channel balance, and the four
interaction-combinator rewrites on a finite port arena with a monomer bath.
-/

namespace Alchemy

/-! ## 1. Multiplicative Linear Logic Formulas and Fontana's Figure 7 Shapes -/

/-- Negation-normal-form MLL⁻ formulas over an atom alphabet `α`. -/
inductive MllFormula (α : Type) where
  | pos : α → MllFormula α
  | neg : α → MllFormula α
  | tensor : MllFormula α → MllFormula α → MllFormula α
  | par : MllFormula α → MllFormula α → MllFormula α
  deriving DecidableEq, Repr

namespace MllFormula

/-- Involutive De Morgan linear negation `(·)⊥`. -/
def dual {α : Type} : MllFormula α → MllFormula α
  | .pos a => .neg a
  | .neg a => .pos a
  | .tensor p q => .par p.dual q.dual
  | .par p q => .tensor p.dual q.dual

theorem dual_involutive {α : Type} (f : MllFormula α) : f.dual.dual = f := by
  induction f with
  | pos _ => rfl
  | neg _ => rfl
  | tensor p q ihp ihq => simp [dual, ihp, ihq]
  | par p q ihp ihq => simp [dual, ihp, ihq]

/-- No MLL⁻ formula equals its own linear negation. -/
theorem dual_ne_self {α : Type} (f : MllFormula α) : f.dual ≠ f := by
  induction f with
  | pos _ => intro h; cases h
  | neg _ => intro h; cases h
  | tensor _ _ _ _ => intro h; cases h
  | par _ _ _ _ => intro h; cases h

/-- Number of literal leaves `ℓ(f) ≥ 1`. -/
def leaves {α : Type} : MllFormula α → Nat
  | .pos _ | .neg _ => 1
  | .tensor p q | .par p q => p.leaves + q.leaves

/-- Number of binary multiplicative connectives `c(f) = ℓ(f) - 1`. -/
def gates {α : Type} : MllFormula α → Nat
  | .pos _ | .neg _ => 0
  | .tensor p q | .par p q => 1 + p.gates + q.gates

def tensorCount {α : Type} : MllFormula α → Nat
  | .pos _ | .neg _ => 0
  | .tensor p q => 1 + p.tensorCount + q.tensorCount
  | .par p q => p.tensorCount + q.tensorCount

def parCount {α : Type} : MllFormula α → Nat
  | .pos _ | .neg _ => 0
  | .tensor p q => p.parCount + q.parCount
  | .par p q => 1 + p.parCount + q.parCount

theorem leaves_pos {α : Type} (f : MllFormula α) : 1 ≤ f.leaves := by
  induction f with
  | pos _ | neg _ => exact Nat.le_refl 1
  | tensor p q ihp _ => exact Nat.le_trans ihp (Nat.le_add_right _ _)
  | par p q ihp _ => exact Nat.le_trans ihp (Nat.le_add_right _ _)

theorem gates_add_one {α : Type} (f : MllFormula α) : f.gates + 1 = f.leaves := by
  induction f with
  | pos _ | neg _ => rfl
  | tensor p q ihp ihq => simp only [gates, leaves]; omega
  | par p q ihp ihq => simp only [gates, leaves]; omega

theorem dual_leaves {α : Type} (f : MllFormula α) : f.dual.leaves = f.leaves := by
  induction f with
  | pos _ | neg _ => rfl
  | tensor p q ihp ihq => simp [dual, leaves, ihp, ihq]
  | par p q ihp ihq => simp [dual, leaves, ihp, ihq]

theorem dual_tensorCount {α : Type} (f : MllFormula α) : f.dual.tensorCount = f.parCount := by
  induction f with
  | pos _ | neg _ => rfl
  | tensor p q ihp ihq => simp [dual, tensorCount, parCount, ihp, ihq]
  | par p q ihp ihq => simp [dual, tensorCount, parCount, ihp, ihq]

theorem dual_parCount {α : Type} (f : MllFormula α) : f.dual.parCount = f.tensorCount := by
  induction f with
  | pos _ | neg _ => rfl
  | tensor p q ihp ihq => simp [dual, tensorCount, parCount, ihp, ihq]
  | par p q ihp ihq => simp [dual, tensorCount, parCount, ihp, ihq]

theorem tensor_add_par_eq_gates {α : Type} (f : MllFormula α) :
    f.tensorCount + f.parCount = f.gates := by
  induction f with
  | pos _ | neg _ => rfl
  | tensor p q ihp ihq => simp only [tensorCount, parCount, gates]; omega
  | par p q ihp ihq => simp only [tensorCount, parCount, gates]; omega

/-- Flattened left-to-right list of literal leaves `(atom, isPositive)`. -/
def leafList {α : Type} : MllFormula α → List (α × Bool)
  | .pos a => [(a, true)]
  | .neg a => [(a, false)]
  | .tensor p q | .par p q => p.leafList ++ q.leafList

theorem leafList_length {α : Type} (f : MllFormula α) : f.leafList.length = f.leaves := by
  induction f with
  | pos _ | neg _ => rfl
  | tensor p q ihp ihq => simp [leafList, leaves, ihp, ihq]
  | par p q ihp ihq => simp [leafList, leaves, ihp, ihq]

theorem leafList_dual {α : Type} (f : MllFormula α) :
    f.dual.leafList = f.leafList.map (fun (a, s) => (a, !s)) := by
  induction f with
  | pos _ | neg _ => rfl
  | tensor p q ihp ihq => simp [dual, leafList, ihp, ihq, List.map_append]
  | par p q ihp ihq => simp [dual, leafList, ihp, ihq, List.map_append]

end MllFormula

/-! ## 2. Theorem 1: Orthodox MLL Cut-Elimination (Rule A) -/

/-- Structural state of an MLL vessel (open conclusion ports, active cuts, and counts
    of atomic identity wires, ⊗-gates, and ⅋-gates). -/
structure MllVessel (α : Type) where
  conclusions : List (MllFormula α)
  cuts : List (MllFormula α)
  axLinks : Nat
  tensorGates : Nat
  parGates : Nat
  deriving DecidableEq, Repr

namespace MllVessel

def countFormula {α : Type} [DecidableEq α] (ψ : MllFormula α) (xs : List (MllFormula α)) : Nat :=
  xs.countP (· == ψ)

/-- Signed net conclusion charge `Q(ψ) = #(ψ) - #(ψ⊥)`. -/
def netCharge {α : Type} [DecidableEq α] (v : MllVessel α) (ψ : MllFormula α) : Int :=
  (countFormula ψ v.conclusions : Int) - (countFormula ψ.dual v.conclusions : Int)

/-- Multiplicative gate asymmetry `J = G_⊗ - G_⅋`. -/
def gateAsymmetry {α : Type} (v : MllVessel α) : Int :=
  (v.tensorGates : Int) - (v.parGates : Int)

/-- Total structural size `S = L_ax + G_⊗ + G_⅋`. -/
def size {α : Type} (v : MllVessel α) : Nat :=
  v.axLinks + v.tensorGates + v.parGates

/-- Elementary steps of Rule A on a bookkeeping record: two formula lists and
    three counters. There is no graph here. Each constructor writes down how the
    counters and lists change. -/
inductive StepA {α : Type} : MllVessel α → MllVessel α → Prop where
  | initiate (pre mid post : List (MllFormula α)) (ψ : MllFormula α)
      (cuts : List (MllFormula α)) (ax tg pg : Nat) :
      StepA
        ⟨pre ++ ψ :: mid ++ ψ.dual :: post, cuts, ax, tg, pg⟩
        ⟨pre ++ mid ++ post, ψ :: cuts, ax, tg, pg⟩
  | initiateSwap (pre mid post : List (MllFormula α)) (ψ : MllFormula α)
      (cuts : List (MllFormula α)) (ax tg pg : Nat) :
      StepA
        ⟨pre ++ ψ.dual :: mid ++ ψ :: post, cuts, ax, tg, pg⟩
        ⟨pre ++ mid ++ post, ψ :: cuts, ax, tg, pg⟩
  | anniTensor (concl : List (MllFormula α)) (cPre cPost : List (MllFormula α))
      (p q : MllFormula α) (ax tg pg : Nat) :
      StepA
        ⟨concl, cPre ++ (.tensor p q) :: cPost, ax, tg + 1, pg + 1⟩
        ⟨concl, cPre ++ p :: q :: cPost, ax, tg, pg⟩
  | anniPar (concl : List (MllFormula α)) (cPre cPost : List (MllFormula α))
      (p q : MllFormula α) (ax tg pg : Nat) :
      StepA
        ⟨concl, cPre ++ (.par p q) :: cPost, ax, tg + 1, pg + 1⟩
        ⟨concl, cPre ++ p :: q :: cPost, ax, tg, pg⟩
  | axSplice (concl : List (MllFormula α)) (cPre cPost : List (MllFormula α))
      (lit : MllFormula α) (ax tg pg : Nat) :
      lit.gates = 0 →
      StepA
        ⟨concl, cPre ++ lit :: cPost, ax + 1, tg, pg⟩
        ⟨concl, cPre ++ cPost, ax, tg, pg⟩
  | axLoop (concl : List (MllFormula α)) (cPre cPost : List (MllFormula α))
      (lit : MllFormula α) (ax tg pg : Nat) :
      lit.gates = 0 →
      StepA
        ⟨concl, cPre ++ lit :: cPost, ax + 2, tg, pg⟩
        ⟨concl, cPre ++ cPost, ax, tg, pg⟩

private theorem countFormula_append {α : Type} [DecidableEq α] (ψ : MllFormula α)
    (xs ys : List (MllFormula α)) :
    countFormula ψ (xs ++ ys) = countFormula ψ xs + countFormula ψ ys := by
  simp [countFormula, List.countP_append]

private theorem countFormula_cons {α : Type} [DecidableEq α] (ψ x : MllFormula α)
    (xs : List (MllFormula α)) :
    countFormula ψ (x :: xs) = (if x = ψ then 1 else 0) + countFormula ψ xs := by
  simp [countFormula, List.countP_cons]
  by_cases h : x = ψ <;> simp [h, Nat.add_comm]

/-- Every `StepA` constructor leaves `netCharge φ` and `gateAsymmetry` unchanged.
    The gate part is read off the constructors, which decrement both gate
    counters together. The charge part uses only `ψ ≠ ψ⊥` when a dual pair of
    conclusions is removed. -/
theorem stepA_conserves_invariants {α : Type} [DecidableEq α]
    {v v' : MllVessel α} (h : StepA v v') (φ : MllFormula α) :
    v'.netCharge φ = v.netCharge φ ∧ v'.gateAsymmetry = v.gateAsymmetry := by
  cases h with
  | initiate pre mid post ψ cuts ax tg pg =>
    refine ⟨?_, rfl⟩
    simp only [netCharge, countFormula_append, countFormula_cons]
    by_cases h1 : ψ = φ
    · subst h1
      have hne : ψ.dual ≠ ψ := MllFormula.dual_ne_self ψ
      have hne' : ψ ≠ ψ.dual := Ne.symm hne
      simp only [↓reduceIte, hne, hne']
      omega
    · by_cases h2 : ψ.dual = φ
      · subst h2
        rw [MllFormula.dual_involutive]
        have hne : ψ ≠ ψ.dual := Ne.symm (MllFormula.dual_ne_self ψ)
        have hne' : ψ.dual ≠ ψ := MllFormula.dual_ne_self ψ
        simp only [↓reduceIte, hne, hne']
        omega
      · have hd1 : ψ ≠ φ.dual := fun heq => h2 (by rw [heq, MllFormula.dual_involutive])
        have hd2 : ψ.dual ≠ φ.dual := fun heq =>
          h1 (by have := congrArg MllFormula.dual heq; simpa [MllFormula.dual_involutive] using this)
        simp only [h1, h2, hd1, hd2, ↓reduceIte]
        omega
  | initiateSwap pre mid post ψ cuts ax tg pg =>
    refine ⟨?_, rfl⟩
    simp only [netCharge, countFormula_append, countFormula_cons]
    by_cases h1 : ψ = φ
    · subst h1
      have hne : ψ.dual ≠ ψ := MllFormula.dual_ne_self ψ
      have hne' : ψ ≠ ψ.dual := Ne.symm hne
      simp only [↓reduceIte, hne, hne']
      omega
    · by_cases h2 : ψ.dual = φ
      · subst h2
        rw [MllFormula.dual_involutive]
        have hne : ψ ≠ ψ.dual := Ne.symm (MllFormula.dual_ne_self ψ)
        have hne' : ψ.dual ≠ ψ := MllFormula.dual_ne_self ψ
        simp only [↓reduceIte, hne, hne']
        omega
      · have hd1 : ψ ≠ φ.dual := fun heq => h2 (by rw [heq, MllFormula.dual_involutive])
        have hd2 : ψ.dual ≠ φ.dual := fun heq =>
          h1 (by have := congrArg MllFormula.dual heq; simpa [MllFormula.dual_involutive] using this)
        simp only [h1, h2, hd1, hd2, ↓reduceIte]
        omega
  | anniTensor _ _ _ _ _ _ _ _ =>
    refine ⟨rfl, ?_⟩; simp only [gateAsymmetry]; omega
  | anniPar _ _ _ _ _ _ _ _ =>
    refine ⟨rfl, ?_⟩; simp only [gateAsymmetry]; omega
  | axSplice _ _ _ _ _ _ _ _ => exact ⟨rfl, rfl⟩
  | axLoop _ _ _ _ _ _ _ _ => exact ⟨rfl, rfl⟩

/-- Read the newly initiated cut from the actual elementary transition. -/
def initiated (u v : MllVessel α) : List (MllFormula α) :=
  if v.conclusions.length < u.conclusions.length then v.cuts.take 1 else []

def cutCost (f : MllFormula α) := f.leaves + 2*f.gates
def pending (fs : List (MllFormula α)) := (fs.map cutCost).sum

private theorem pending_append (xs ys : List (MllFormula α)) :
    pending (xs++ys) = pending xs + pending ys := by simp [pending,List.sum_append]

private theorem pending_cons (f : MllFormula α) (fs : List (MllFormula α)) :
    pending (f::fs) = cutCost f + pending fs := rfl

theorem stepA_work {u v : MllVessel α} (h : StepA u v) :
    v.conclusions.length + 2*(initiated u v).length = u.conclusions.length ∧
    v.size + pending u.cuts + pending (initiated u v) ≤ u.size + pending v.cuts := by
  cases h with
  | initiate | initiateSwap =>
    simp only [initiated,List.length_append,List.length_cons,size]
    rw [ite_eq_left (by omega)]
    simp [pending,List.sum_cons]; omega
  | anniTensor | anniPar =>
    simp [initiated,size,cutCost,MllFormula.leaves,MllFormula.gates,pending]
    omega
  | axSplice _ _ _ lit _ _ _ hg | axLoop _ _ _ lit _ _ _ hg =>
    have hl := lit.gates_add_one
    simp [initiated,size,cutCost,hg,pending]
    omega

/-- The labels are collected from the elementary execution, including loops. -/
inductive ReductionTrace : MllVessel α → List (MllFormula α) → MllVessel α → Prop where
  | nil (v) : ReductionTrace v [] v
  | step {u v w fs} : StepA u v → ReductionTrace v fs w →
      ReductionTrace u (initiated u v ++ fs) w

theorem ReductionTrace.work {u v : MllVessel α} {cuts} (tr : ReductionTrace u cuts v) :
    v.conclusions.length+2*cuts.length = u.conclusions.length ∧
    v.size + pending u.cuts + pending cuts ≤ u.size + pending v.cuts := by
  induction tr with
  | nil => simp [pending]
  | step h _ ih =>
    have := stepA_work h
    rw [List.length_append,pending_append]
    constructor <;> omega

theorem cutCost_exact (f : MllFormula α) : cutCost f = 3*f.leaves-2 := by
  have := f.gates_add_one
  unfold cutCost; omega

/-- On a `StepA` trace between two states without pending cuts, each initiated
    cut removes two conclusions and at least 3ℓ−2 from the size counter, so the
    number of cuts is bounded by the initial size and by half the initial
    conclusions. A potential argument on the counter model `StepA`. -/
theorem closed_ruleA_bound {u v : MllVessel α} {cuts} (tr : ReductionTrace u cuts v)
    (hu : u.cuts=[]) (hv : v.cuts=[]) :
    v.conclusions.length+2*cuts.length = u.conclusions.length ∧
    v.size + (cuts.map (fun f => 3*f.leaves-2)).sum ≤ u.size ∧
    cuts.length ≤ min u.size (u.conclusions.length/2) := by
  obtain ⟨ports,cost⟩ := tr.work
  rw [hu,hv] at cost
  have lower (fs : List (MllFormula α)) : fs.length ≤ pending fs := by
    induction fs with
    | nil => exact Nat.le_refl _
    | cons f fs ih =>
      rw [pending_cons,List.length_cons]
      have := f.leaves_pos
      unfold cutCost
      omega
  have each := lower cuts
  change v.size + 0 + pending cuts ≤ u.size + 0 at cost
  have eq : pending cuts = (cuts.map (fun f => 3*f.leaves-2)).sum := by
    rw [pending,show @cutCost α = (fun f => 3*f.leaves-2) from funext cutCost_exact]
  exact ⟨ports,by omega, Nat.le_min.mpr ⟨by omega,by omega⟩⟩

end MllVessel

/-! ## 3. Theorem 2: Fontana's Figure 7 Rule (Rule B) and the Water-Lock Theorem -/

/-- Raw representation of a cut-free MLL proof structure. The ordered conclusions
    number literal occurrences from left to right. `WellFormed` checks the signed
    involutive axiom matching and `checkDanosRegnier` tests switching correctness. -/
structure ProofNetMol (α : Type) where
  conclusions : List (MllFormula α)
  partner : List Nat
  deriving DecidableEq, Repr

namespace ProofNetMol

def allLeaves {α : Type} (m : ProofNetMol α) : List (α × Bool) :=
  (m.conclusions.map MllFormula.leafList).flatten

def totalLeaves {α : Type} (m : ProofNetMol α) : Nat :=
  (m.conclusions.map MllFormula.leaves).sum

def tensorGates {α : Type} (m : ProofNetMol α) : Nat :=
  (m.conclusions.map MllFormula.tensorCount).sum

def parGates {α : Type} (m : ProofNetMol α) : Nat :=
  (m.conclusions.map MllFormula.parCount).sum

/-- The canonical η-expanded identity proof-net `Π_η(ψ)` proving `⊢ ψ, ψ⊥`
    ("water" `ψ — ψ⊥` in Fontana's Figure 7), linking leaf `k` of `ψ` (`0 ≤ k < ℓ`)
    directly to leaf `k` of `ψ⊥` (`ℓ + k`). -/
def etaIdentity {α : Type} (ψ : MllFormula α) : ProofNetMol α :=
  let ℓ := ψ.leaves
  { conclusions := [ψ, ψ.dual]
    partner := (List.range ℓ).map (· + ℓ) ++ (List.range ℓ).map (· + 0) }

def isEtaIdentity {α : Type} [DecidableEq α] (m : ProofNetMol α) : Bool :=
  match m.conclusions with
  | [ψ, χ] => (χ == ψ.dual) && (m == etaIdentity ψ)
  | _ => false

theorem etaIdentity_isEta {α : Type} [DecidableEq α] (ψ : MllFormula α) :
    (etaIdentity ψ).isEtaIdentity = true := by
  simp [isEtaIdentity, etaIdentity]

variable {α : Type}

abbrev Forest (α : Type) := List (MllFormula α)

def width (f : Forest α) := (f.map MllFormula.leaves).sum
def literals (f : Forest α) := f.flatMap MllFormula.leafList
def dualLit (x : α × Bool) := (x.1, !x.2)

@[simp] theorem width_append (a b : Forest α) : width (a ++ b) = width a + width b := by
  simp [width, List.sum_append]
@[simp] theorem width_cons (a : MllFormula α) (b : Forest α) :
    width (a :: b) = a.leaves + width b := rfl
@[simp] theorem width_nil : width ([] : Forest α) = 0 := rfl
@[simp] theorem literals_length (a : Forest α) : (literals a).length = width a := by
  induction a with
  | nil => rfl
  | cons f fs ih => simpa [literals, MllFormula.leafList_length] using congrArg (f.leaves + ·) ih

/-- Read a partner at a natural index. Every use in the validity theorem is in bounds. -/
def mate (m : ProofNetMol α) (i : Nat) := m.partner.getD i 0
def lit (m : ProofNetMol α) (i : Nat) := (literals m.conclusions)[i]?

/-- A cut-free MLL proof structure has a signed involutive axiom matching
    without fixed points. Proof-net correctness additionally requires every
    Danos–Regnier switching to be connected and acyclic. -/
def WellFormed (m : ProofNetMol α) : Prop :=
  m.partner.length = width m.conclusions ∧
  ∀ i : Fin (width m.conclusions),
    m.mate i < width m.conclusions ∧ m.mate (m.mate i) = i ∧
    m.mate i ≠ i.val ∧ m.lit (m.mate i) = (m.lit i).map dualLit

instance [DecidableEq α] (m : ProofNetMol α) : Decidable m.WellFormed := by
  unfold WellFormed
  infer_instance

def head_exits (m : ProofNetMol α) (n : Nat) : Prop :=
  ∀ i : Fin n, n ≤ m.mate i

instance (m : ProofNetMol α) (n : Nat) : Decidable (head_exits m n) := by
  unfold head_exits
  infer_instance

def tabulate (n : Nat) (f : Nat → Nat) := (List.range n).map f

@[simp] theorem tabulate_length (n : Nat) (f : Nat → Nat) : (tabulate n f).length = n := by
  simp [tabulate]
@[simp] theorem tabulate_read (n : Nat) (f : Nat → Nat) {i : Nat} (hi : i < n) :
    (tabulate n f).getD i 0 = f i := by
  simp [List.getD_eq_getElem?_getD, tabulate, hi]

/-- Read the old neighbour of a surviving leaf. If it hits cut position k,
    follow the other head's k-th wire out into the opposite forest. -/
def spliceMate (n g : Nat) (a b : Nat → Nat) (i : Nat) : Nat :=
  if i < g then
    let j := a (n + i)
    if j < n then g + (b j - n) else j - n
  else
    let j := b (n + (i - g))
    if j < n then a j - n else g + (j - n)

def primary (n : Nat) (g d : Forest α) (a b : ProofNetMol α) : ProofNetMol α :=
  ⟨g ++ d, tabulate (width g + width d) (spliceMate n (width g) a.mate b.mate)⟩

/-- Figure 7 at the two selected heads. Check the boundary before indexing. -/
def fig7SpliceHead [DecidableEq α] (ψ : MllFormula α) (a b : ProofNetMol α) :
    Option (ProofNetMol α × ProofNetMol α) :=
  match a.conclusions, b.conclusions with
  | f :: g, h :: d =>
    if f = ψ ∧ h = ψ.dual ∧ a.WellFormed ∧ b.WellFormed ∧
        head_exits a ψ.leaves ∧ head_exits b ψ.leaves then
      some (primary ψ.leaves g d a b, etaIdentity ψ)
    else none
  | _, _ => none

/-! ### Verification on Fontana's Exact Figure 7 Proof-Nets (WP-96-027, p. 36 & p. 83) -/

inductive Fig7Atom where | A | B | C | D
  deriving DecidableEq, Repr

section Fig7Example
open Fig7Atom

/-- `β = (A ⊗ B⊥) ⊗ C`. -/
def fig7_beta : MllFormula Fig7Atom :=
  .tensor (.tensor (.pos A) (.neg B)) (.pos C)

/-- `α = (A⊥ ⅋ B) ⅋ (C⊥ ⊗ D)`. -/
def fig7_alpha : MllFormula Fig7Atom :=
  .par (.par (.neg A) (.pos B)) (.tensor (.neg C) (.pos D))

/-- `γ = D⊥`. -/
def fig7_gamma : MllFormula Fig7Atom := .neg D

/-- `δ = A ⊗ (B⊥ ⊗ C)`. -/
def fig7_delta : MllFormula Fig7Atom :=
  .tensor (.pos A) (.tensor (.neg B) (.pos C))

/-- Verify `β⊥ = (A⊥ ⅋ B) ⅋ C⊥` as drawn in Figure 7 (p. 36) and stated on p. 83. -/
theorem fig7_beta_dual :
    fig7_beta.dual = .par (.par (.neg A) (.pos B)) (.neg C) := rfl

/-- Reactant 1 (`⊢ β, α, γ`): links `0↔3, 1↔4, 2↔5, 6↔7`. -/
def fig7_reactant1 : ProofNetMol Fig7Atom :=
  { conclusions := [fig7_beta, fig7_alpha, fig7_gamma]
    partner := [3, 4, 5, 0, 1, 2, 7, 6] }

/-- Reactant 2 (`⊢ β⊥, δ`): links `0↔3, 1↔4, 2↔5`. -/
def fig7_reactant2 : ProofNetMol Fig7Atom :=
  { conclusions := [fig7_beta.dual, fig7_delta]
    partner := [3, 4, 5, 0, 1, 2] }

/-- Primary product `Π'₁` (`⊢ α, γ, δ`): links `0↔5, 1↔6, 2↔7, 3↔4`. -/
def fig7_product1 : ProofNetMol Fig7Atom :=
  { conclusions := [fig7_alpha, fig7_gamma, fig7_delta]
    partner := [5, 6, 7, 4, 3, 0, 1, 2] }

/-- **Exact Check of Fontana's Figure 7:** `fig7SpliceHead` on `(Π₁, Π₂)` yields
    `(Π'₁, Π_η(β))`, and colliding `Π_η(β)` with `Π₂` is an exact no-op! -/
theorem fig7_esterification_exact :
    fig7SpliceHead fig7_beta fig7_reactant1 fig7_reactant2 =
      some (fig7_product1, etaIdentity fig7_beta) ∧
    fig7SpliceHead fig7_beta (etaIdentity fig7_beta) fig7_reactant2 =
      some (fig7_reactant2, etaIdentity fig7_beta) := by
  decide

end Fig7Example

/-! ### Danos–Regnier switchings of the formula occurrence forest -/

private abbrev DREdge := Nat × Nat

private structure DRGraph where
  next : Nat := 0
  leavesRev : List Nat := []
  fixed : List DREdge := []
  choices : List (DREdge × DREdge) := []

/-- Number each formula occurrence in preorder. A tensor contributes both
    premise edges and a par contributes a binary choice of premise edges. -/
private def DRGraph.addFormula (graph : DRGraph) (f : MllFormula α) : DRGraph :=
  match f with
  | .pos _ | .neg _ => {graph with next := graph.next+1, leavesRev := graph.next :: graph.leavesRev}
  | .tensor l r | .par l r =>
    let left := DRGraph.addFormula {graph with next := graph.next+1} l
    let both := left.addFormula r
    let e₁ := (graph.next, graph.next+1)
    let e₂ := (graph.next, left.next)
    match f with
    | .tensor .. => {both with fixed := e₁ :: e₂ :: both.fixed}
    | _ => {both with choices := (e₁,e₂) :: both.choices}

/-- Start with one component per vertex. Each edge must merge two components,
    and all vertices must end in the same component. -/
private def switchingIsTree (components : List Nat) : List DREdge → Bool
  | [] => match components with
    | [] => false
    | c :: cs => cs.all (· == c)
  | (u,v) :: rest =>
    let cu := components.getD u 0
    let cv := components.getD v 0
    cu != cv && switchingIsTree (components.map (fun c => if c == cv then cu else c)) rest

private def allSwitchings (vertices : Nat) (edges : List DREdge) : List (DREdge × DREdge) → Bool
  | [] => switchingIsTree (List.range vertices) edges
  | (left,right) :: more =>
    allSwitchings vertices (left :: edges) more && allSwitchings vertices (right :: edges) more

/-- Test connectedness and acyclicity in all 2^parGates switchings. The
    partner table must pair the leaves. Signed literal compatibility is checked
    separately by `WellFormed`. -/
def checkDanosRegnier (m : ProofNetMol α) : Bool :=
  let graph := m.conclusions.foldl DRGraph.addFormula {}
  let leaves := graph.leavesRev.reverse
  let indices := List.range leaves.length
  m.partner.length == leaves.length &&
    indices.all (fun i =>
      let j := m.mate i
      j < leaves.length && j != i && m.mate j == i) &&
    let wires := indices.filterMap fun i =>
      let j := m.mate i
      if i < j then some (leaves.getD i 0, leaves.getD j 0) else none
    allSwitchings graph.next (wires ++ graph.fixed) graph.choices

/-- The four nets of the Figure 7 example pass the check, by evaluation. -/
theorem fig7_danosRegnier :
    checkDanosRegnier fig7_reactant1 = true ∧ checkDanosRegnier fig7_reactant2 = true ∧
    checkDanosRegnier fig7_product1 = true ∧ checkDanosRegnier (etaIdentity fig7_beta) = true := by
  decide

/-- Kimi's two tensors and two crossing axiom links form one cycle. -/
theorem cyclic_proof_structure :
    let m : ProofNetMol Fig7Atom := ⟨[.tensor (.pos .A) (.pos .B), .tensor (.neg .A) (.neg .B)],
      [2,3,0,1]⟩
    m.WellFormed ∧ checkDanosRegnier m = false := by decide

/-- Keeping the left par premise gives a tree. Keeping the right closes a
    cycle through the tensor and disconnects the B axiom wire. -/
theorem mixed_switching_proof_structure :
    let m : ProofNetMol Fig7Atom := ⟨[.tensor (.pos .A) (.par (.pos .B) (.neg .A)), .neg .B],
      [2,3,0,1]⟩
    m.WellFormed ∧ checkDanosRegnier m = false := by decide

/-! ### Universal Danos–Regnier correctness of canonical identity nets -/

private def formulaSize {α : Type} (f : MllFormula α) := f.leaves + f.gates

private def leavesFrom {α : Type} (start : Nat) : MllFormula α → List Nat
  | .pos _ | .neg _ => [start]
  | .tensor l r | .par l r =>
    leavesFrom (start + 1) l ++ leavesFrom (start + 1 + formulaSize l) r

private def fixedFrom {α : Type} (start : Nat) : MllFormula α → List DREdge
  | .pos _ | .neg _ => []
  | .tensor l r =>
    (start, start + 1) :: (start, start + 1 + formulaSize l) ::
      (fixedFrom (start + 1 + formulaSize l) r ++ fixedFrom (start + 1) l)
  | .par l r =>
    fixedFrom (start + 1 + formulaSize l) r ++ fixedFrom (start + 1) l

private def choicesFrom {α : Type} (start : Nat) : MllFormula α →
    List (DREdge × DREdge)
  | .pos _ | .neg _ => []
  | .tensor l r =>
    choicesFrom (start + 1 + formulaSize l) r ++ choicesFrom (start + 1) l
  | .par l r =>
    ((start, start + 1), (start, start + 1 + formulaSize l)) ::
      (choicesFrom (start + 1 + formulaSize l) r ++ choicesFrom (start + 1) l)

private theorem formulaSize_dual {α : Type} (f : MllFormula α) :
    formulaSize f.dual = formulaSize f := by
  have h := f.tensor_add_par_eq_gates
  have hd := f.dual.tensor_add_par_eq_gates
  rw [MllFormula.dual_tensorCount, MllFormula.dual_parCount] at hd
  simp only [formulaSize, MllFormula.dual_leaves]
  omega

private theorem DRGraph.addFormula_spec {α : Type} (graph : DRGraph) (f : MllFormula α) :
    graph.addFormula f =
      { next := graph.next + formulaSize f
        leavesRev := (leavesFrom graph.next f).reverse ++ graph.leavesRev
        fixed := fixedFrom graph.next f ++ graph.fixed
        choices := choicesFrom graph.next f ++ graph.choices } := by
  induction f generalizing graph with
  | pos _ | neg _ => rfl
  | tensor l r ihl ihr =>
    simp only [DRGraph.addFormula]
    rw [ihl, ihr]
    simp only [formulaSize, MllFormula.leaves, MllFormula.gates, leavesFrom, fixedFrom,
      choicesFrom, List.reverse_append, List.append_assoc]
    congr 1 <;> first | omega |
      (congr 2; exact (List.append_assoc ..).symm)
  | par l r ihl ihr =>
    simp only [DRGraph.addFormula]
    rw [ihl, ihr]
    simp only [formulaSize, MllFormula.leaves, MllFormula.gates, leavesFrom, fixedFrom,
      choicesFrom, List.reverse_append, List.append_assoc]
    congr 1 <;> first | omega |
      (congr 1; exact (List.append_assoc ..).symm)

private theorem leavesFrom_length {α : Type} (start : Nat) (f : MllFormula α) :
    (leavesFrom start f).length = f.leaves := by
  induction f generalizing start with
  | pos _ | neg _ => rfl
  | tensor l r ihl ihr | par l r ihl ihr =>
    simp [leavesFrom, MllFormula.leaves, ihl, ihr]

private theorem fixedFrom_length {α : Type} (start : Nat) (f : MllFormula α) :
    (fixedFrom start f).length = 2 * f.tensorCount := by
  induction f generalizing start with
  | pos _ | neg _ => rfl
  | tensor l r ihl ihr =>
    simp [fixedFrom, MllFormula.tensorCount, ihl, ihr]
    omega
  | par l r ihl ihr =>
    simp [fixedFrom, MllFormula.tensorCount, ihl, ihr]
    omega

private theorem choicesFrom_length {α : Type} (start : Nat) (f : MllFormula α) :
    (choicesFrom start f).length = f.parCount := by
  induction f generalizing start with
  | pos _ | neg _ => rfl
  | tensor l r ihl ihr | par l r ihl ihr =>
    simp [choicesFrom, MllFormula.parCount, ihl, ihr]
    omega

private inductive DRReach (edges : List DREdge) : Nat → Nat → Prop where
  | refl (u : Nat) : DRReach edges u u
  | step {u v w : Nat} : (u, v) ∈ edges ∨ (v, u) ∈ edges →
      DRReach edges v w → DRReach edges u w

private theorem DRReach.single {edges : List DREdge} {u v : Nat}
    (h : (u, v) ∈ edges ∨ (v, u) ∈ edges) : DRReach edges u v :=
  .step h (.refl _)

private theorem DRReach.trans {edges : List DREdge} {u v w : Nat}
    (h : DRReach edges u v) (k : DRReach edges v w) : DRReach edges u w := by
  induction h with
  | refl => exact k
  | step e _ ih => exact .step e (ih k)

private theorem DRReach.symm {edges : List DREdge} {u v : Nat}
    (h : DRReach edges u v) : DRReach edges v u := by
  induction h with
  | refl => exact .refl _
  | @step u v w e _ ih =>
    exact ih.trans (.single e.symm)

private theorem DRReach.mono {edges edges' : List DREdge} {u v : Nat}
    (h : DRReach edges u v) (sub : ∀ e ∈ edges, e ∈ edges') : DRReach edges' u v := by
  induction h with
  | refl => exact .refl _
  | @step u v w e _ ih =>
    apply DRReach.step _ ih
    rcases e with h | h
    · exact Or.inl (sub _ h)
    · exact Or.inr (sub _ h)

private def pairWires {α : Type} (f : MllFormula α) (a b : Nat) : List DREdge :=
  (leavesFrom a f).zip (leavesFrom b f.dual)

private def pairFixed {α : Type} (f : MllFormula α) (a b : Nat) : List DREdge :=
  fixedFrom b f.dual ++ fixedFrom a f

private def pairChoices {α : Type} (f : MllFormula α) (a b : Nat) :
    List (DREdge × DREdge) :=
  choicesFrom b f.dual ++ choicesFrom a f

private def pairSupport {α : Type} (f : MllFormula α) (a b u : Nat) : Prop :=
  (a ≤ u ∧ u < a + formulaSize f) ∨ (b ≤ u ∧ u < b + formulaSize f.dual)

private inductive Selected : List (DREdge × DREdge) → List DREdge → Prop where
  | nil : Selected [] []
  | left {left right : DREdge} {choices rest} : Selected choices rest →
      Selected ((left, right) :: choices) (left :: rest)
  | right {left right : DREdge} {choices rest} : Selected choices rest →
      Selected ((left, right) :: choices) (right :: rest)

private theorem Selected.append_iff {xs ys : List (DREdge × DREdge)} {edges : List DREdge} :
    Selected (xs ++ ys) edges ↔ ∃ ex ey, Selected xs ex ∧ Selected ys ey ∧ edges = ex ++ ey := by
  induction xs generalizing edges with
  | nil =>
    simp only [List.nil_append]
    constructor
    · intro h; exact ⟨[], edges, .nil, h, rfl⟩
    · rintro ⟨ex, ey, hx, hy, rfl⟩
      cases hx
      exact hy
  | cons x xs ih =>
    rcases x with ⟨left, right⟩
    constructor
    · intro h
      cases h with
      | left h =>
        obtain ⟨ex, ey, hx, hy, rfl⟩ := ih.mp h
        exact ⟨left :: ex, ey, .left hx, hy, rfl⟩
      | right h =>
        obtain ⟨ex, ey, hx, hy, rfl⟩ := ih.mp h
        exact ⟨right :: ex, ey, .right hx, hy, rfl⟩
    · rintro ⟨ex, ey, hx, hy, rfl⟩
      cases hx with
      | @left _ _ _ tail hx => exact .left (ih.mpr ⟨tail, ey, hx, hy, rfl⟩)
      | @right _ _ _ tail hx => exact .right (ih.mpr ⟨tail, ey, hx, hy, rfl⟩)

private theorem Selected.length {choices : List (DREdge × DREdge)} {edges : List DREdge}
    (h : Selected choices edges) : edges.length = choices.length := by
  induction h <;> simp_all

private theorem formulaSize_tensor {α : Type} (l r : MllFormula α) :
    formulaSize (.tensor l r) = 1 + formulaSize l + formulaSize r := by
  simp only [formulaSize, MllFormula.leaves, MllFormula.gates]
  omega

private theorem formulaSize_par {α : Type} (l r : MllFormula α) :
    formulaSize (.par l r) = 1 + formulaSize l + formulaSize r := by
  simp only [formulaSize, MllFormula.leaves, MllFormula.gates]
  omega

private theorem formulaSize_pos {α : Type} (f : MllFormula α) : 0 < formulaSize f := by
  have h := f.leaves_pos
  simp only [formulaSize]
  omega

private theorem pairSupport_tensor {α : Type} (l r : MllFormula α) (a b u : Nat) :
    pairSupport (.tensor l r) a b u ↔
      u = a ∨ u = b ∨ pairSupport l (a + 1) (b + 1) u ∨
        pairSupport r (a + 1 + formulaSize l) (b + 1 + formulaSize l.dual) u := by
  simp only [pairSupport, MllFormula.dual, formulaSize_tensor, formulaSize_par]
  have hl := formulaSize_pos l
  have hr := formulaSize_pos r
  have hdl := formulaSize_pos l.dual
  have hdr := formulaSize_pos r.dual
  constructor
  · rintro (⟨ha, hu⟩ | ⟨hb, hu⟩)
    · by_cases h : u = a
      · exact Or.inl h
      · by_cases hr : a + 1 + formulaSize l ≤ u
        · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨by omega, by omega⟩
        · exact Or.inr <| Or.inr <| Or.inl <| Or.inl ⟨by omega, by omega⟩
    · by_cases h : u = b
      · exact Or.inr <| Or.inl h
      · by_cases hr : b + 1 + formulaSize l.dual ≤ u
        · exact Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨by omega, by omega⟩
        · exact Or.inr <| Or.inr <| Or.inl <| Or.inr ⟨by omega, by omega⟩
  · rintro (rfl | rfl | (hl | hr) | (hl | hr))
    · exact Or.inl ⟨Nat.le_refl _, by omega⟩
    · exact Or.inr ⟨Nat.le_refl _, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩

private theorem pairSupport_par {α : Type} (l r : MllFormula α) (a b u : Nat) :
    pairSupport (.par l r) a b u ↔
      u = a ∨ u = b ∨ pairSupport l (a + 1) (b + 1) u ∨
        pairSupport r (a + 1 + formulaSize l) (b + 1 + formulaSize l.dual) u := by
  simp only [pairSupport, MllFormula.dual, formulaSize_tensor, formulaSize_par]
  have hl := formulaSize_pos l
  have hr := formulaSize_pos r
  have hdl := formulaSize_pos l.dual
  have hdr := formulaSize_pos r.dual
  constructor
  · rintro (⟨ha, hu⟩ | ⟨hb, hu⟩)
    · by_cases h : u = a
      · exact Or.inl h
      · by_cases hr : a + 1 + formulaSize l ≤ u
        · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨by omega, by omega⟩
        · exact Or.inr <| Or.inr <| Or.inl <| Or.inl ⟨by omega, by omega⟩
    · by_cases h : u = b
      · exact Or.inr <| Or.inl h
      · by_cases hr : b + 1 + formulaSize l.dual ≤ u
        · exact Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨by omega, by omega⟩
        · exact Or.inr <| Or.inr <| Or.inl <| Or.inr ⟨by omega, by omega⟩
  · rintro (rfl | rfl | (hl | hr) | (hl | hr))
    · exact Or.inl ⟨Nat.le_refl _, by omega⟩
    · exact Or.inr ⟨Nat.le_refl _, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩

private def pairEdges {α : Type} (f : MllFormula α) (a b : Nat)
    (selected : List DREdge) : List DREdge :=
  selected ++ pairWires f a b ++ pairFixed f a b

private theorem pairWires_tensor {α : Type} (l r : MllFormula α) (a b : Nat) :
    pairWires (.tensor l r) a b =
      pairWires l (a + 1) (b + 1) ++
        pairWires r (a + 1 + formulaSize l) (b + 1 + formulaSize l.dual) := by
  simp only [pairWires, leavesFrom, MllFormula.dual]
  rw [List.zip_append]
  simp only [leavesFrom_length, MllFormula.dual_leaves]

private theorem pairWires_par {α : Type} (l r : MllFormula α) (a b : Nat) :
    pairWires (.par l r) a b =
      pairWires l (a + 1) (b + 1) ++
        pairWires r (a + 1 + formulaSize l) (b + 1 + formulaSize l.dual) := by
  simp only [pairWires, leavesFrom, MllFormula.dual]
  rw [List.zip_append]
  simp only [leavesFrom_length, MllFormula.dual_leaves]

private theorem pairSupport_first {α : Type} (f : MllFormula α) (a b : Nat) :
    pairSupport f a b a :=
  Or.inl ⟨Nat.le_refl _, by have := formulaSize_pos f; omega⟩

private theorem pairSupport_second {α : Type} (f : MllFormula α) (a b : Nat) :
    pairSupport f a b b :=
  Or.inr ⟨Nat.le_refl _, by have := formulaSize_pos f.dual; omega⟩

private theorem pairConnected {α : Type} (f : MllFormula α) :
    ∀ (a b : Nat) {selected : List DREdge}, Selected (pairChoices f a b) selected →
      ∀ u, pairSupport f a b u → ∀ v, pairSupport f a b v →
        DRReach (pairEdges f a b selected) u v := by
  induction f with
  | pos x | neg x =>
    intro a b selected h u hu v hv
    cases h
    have hu' : u = a ∨ u = b := by
      simp only [pairSupport, MllFormula.dual, formulaSize, MllFormula.leaves,
        MllFormula.gates] at hu
      omega
    have hv' : v = a ∨ v = b := by
      simp only [pairSupport, MllFormula.dual, formulaSize, MllFormula.leaves,
        MllFormula.gates] at hv
      omega
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
    · exact .refl _
    · exact .single (Or.inl (by simp [pairEdges, pairWires, leavesFrom, MllFormula.dual,
        pairFixed, fixedFrom]))
    · exact .single (Or.inr (by simp [pairEdges, pairWires, leavesFrom, MllFormula.dual,
        pairFixed, fixedFrom]))
    · exact .refl _
  | tensor l r ihl ihr =>
    intro a b selected h
    simp only [pairChoices, MllFormula.dual, choicesFrom] at h
    have body {rest : List DREdge}
        (hrest : Selected
          ((choicesFrom (b + 1 + formulaSize l.dual) r.dual ++ choicesFrom (b + 1) l.dual) ++
            (choicesFrom (a + 1 + formulaSize l) r ++ choicesFrom (a + 1) l)) rest)
        {rootEdge : DREdge}
        (hroot : rootEdge = (b, b + 1) ∨ rootEdge = (b, b + 1 + formulaSize l.dual)) :
        ∀ u, pairSupport (.tensor l r) a b u → ∀ v, pairSupport (.tensor l r) a b v →
          DRReach (pairEdges (.tensor l r) a b (rootEdge :: rest)) u v := by
      obtain ⟨eduals, ef, hduals, hf, rfl⟩ :=
        (Selected.append_iff
          (xs := choicesFrom (b + 1 + formulaSize l.dual) r.dual ++ choicesFrom (b + 1) l.dual)
          (ys := choicesFrom (a + 1 + formulaSize l) r ++ choicesFrom (a + 1) l)).mp hrest
      obtain ⟨edr, edl, hdr, hdl, rfl⟩ :=
        (Selected.append_iff (xs := choicesFrom (b + 1 + formulaSize l.dual) r.dual)
          (ys := choicesFrom (b + 1) l.dual)).mp hduals
      obtain ⟨er, el, hr, hl, rfl⟩ :=
        (Selected.append_iff (xs := choicesFrom (a + 1 + formulaSize l) r)
          (ys := choicesFrom (a + 1) l)).mp hf
      let selected := rootEdge :: ((edr ++ edl) ++ (er ++ el))
      let edges := pairEdges (.tensor l r) a b selected
      have leftSel : Selected (pairChoices l (a + 1) (b + 1)) (edl ++ el) :=
        Selected.append_iff.mpr ⟨edl, el, hdl, hl, rfl⟩
      have rightSel : Selected
          (pairChoices r (a + 1 + formulaSize l) (b + 1 + formulaSize l.dual)) (edr ++ er) :=
        Selected.append_iff.mpr ⟨edr, er, hdr, hr, rfl⟩
      have leftPath {u v : Nat} (hu : pairSupport l (a + 1) (b + 1) u)
          (hv : pairSupport l (a + 1) (b + 1) v) : DRReach edges u v := by
        apply DRReach.mono (ihl (a + 1) (b + 1) leftSel u hu v hv)
        intro e he
        simp only [edges, selected, pairEdges, pairWires_tensor, pairFixed, MllFormula.dual,
          fixedFrom, List.mem_append, List.mem_cons] at he ⊢
        grind
      have rightPath {u v : Nat}
          (hu : pairSupport r (a + 1 + formulaSize l) (b + 1 + formulaSize l.dual) u)
          (hv : pairSupport r (a + 1 + formulaSize l) (b + 1 + formulaSize l.dual) v) :
          DRReach edges u v := by
        apply DRReach.mono (ihr (a + 1 + formulaSize l) (b + 1 + formulaSize l.dual)
          rightSel u hu v hv)
        intro e he
        simp only [edges, selected, pairEdges, pairWires_tensor, pairFixed, MllFormula.dual,
          fixedFrom, List.mem_append, List.mem_cons] at he ⊢
        grind
      have rootLeft : DRReach edges (a + 1) a := .single (Or.inr (by
        simp [edges, selected, pairEdges, pairFixed, MllFormula.dual, fixedFrom]))
      have rootRight : DRReach edges (a + 1 + formulaSize l) a := .single (Or.inr (by
        simp [edges, selected, pairEdges, pairFixed, MllFormula.dual, fixedFrom]))
      have rootDual : DRReach edges b a := by
        rcases hroot with rfl | rfl
        · exact (DRReach.single (Or.inl (by simp [edges, selected, pairEdges]))).trans
            ((leftPath (pairSupport_second _ _ _) (pairSupport_first _ _ _)).trans rootLeft)
        · exact (DRReach.single (Or.inl (by simp [edges, selected, pairEdges]))).trans
            ((rightPath (pairSupport_second _ _ _) (pairSupport_first _ _ _)).trans rootRight)
      have toRoot {u : Nat} (hu : pairSupport (.tensor l r) a b u) : DRReach edges u a := by
        rcases (pairSupport_tensor l r a b u).mp hu with rfl | rfl | hu | hu
        · exact .refl _
        · exact rootDual
        · exact (leftPath hu (pairSupport_first _ _ _)).trans rootLeft
        · exact (rightPath hu (pairSupport_first _ _ _)).trans rootRight
      intro u hu v hv
      exact (toRoot hu).trans (toRoot hv).symm
    cases h with
    | left h => exact body h (Or.inl rfl)
    | right h => exact body h (Or.inr rfl)
  | par l r ihl ihr =>
    intro a b selected h
    simp only [pairChoices, MllFormula.dual, choicesFrom] at h
    have body {edr edl er el : List DREdge}
        (hdr : Selected (choicesFrom (b + 1 + formulaSize l.dual) r.dual) edr)
        (hdl : Selected (choicesFrom (b + 1) l.dual) edl)
        (hr : Selected (choicesFrom (a + 1 + formulaSize l) r) er)
        (hl : Selected (choicesFrom (a + 1) l) el)
        {rootEdge : DREdge}
        (hroot : rootEdge = (a, a + 1) ∨ rootEdge = (a, a + 1 + formulaSize l)) :
        ∀ u, pairSupport (.par l r) a b u → ∀ v, pairSupport (.par l r) a b v →
          DRReach (pairEdges (.par l r) a b ((edr ++ edl) ++ rootEdge :: (er ++ el))) u v := by
      let selected := (edr ++ edl) ++ rootEdge :: (er ++ el)
      let edges := pairEdges (.par l r) a b selected
      have leftSel : Selected (pairChoices l (a + 1) (b + 1)) (edl ++ el) :=
        Selected.append_iff.mpr ⟨edl, el, hdl, hl, rfl⟩
      have rightSel : Selected
          (pairChoices r (a + 1 + formulaSize l) (b + 1 + formulaSize l.dual)) (edr ++ er) :=
        Selected.append_iff.mpr ⟨edr, er, hdr, hr, rfl⟩
      have leftPath {u v : Nat} (hu : pairSupport l (a + 1) (b + 1) u)
          (hv : pairSupport l (a + 1) (b + 1) v) : DRReach edges u v := by
        apply DRReach.mono (ihl (a + 1) (b + 1) leftSel u hu v hv)
        intro e he
        simp only [edges, selected, pairEdges, pairWires_par, pairFixed, MllFormula.dual,
          fixedFrom, List.mem_append, List.mem_cons] at he ⊢
        grind
      have rightPath {u v : Nat}
          (hu : pairSupport r (a + 1 + formulaSize l) (b + 1 + formulaSize l.dual) u)
          (hv : pairSupport r (a + 1 + formulaSize l) (b + 1 + formulaSize l.dual) v) :
          DRReach edges u v := by
        apply DRReach.mono (ihr (a + 1 + formulaSize l) (b + 1 + formulaSize l.dual)
          rightSel u hu v hv)
        intro e he
        simp only [edges, selected, pairEdges, pairWires_par, pairFixed, MllFormula.dual,
          fixedFrom, List.mem_append, List.mem_cons] at he ⊢
        grind
      have rootLeft : DRReach edges (b + 1) b := .single (Or.inr (by
        simp [edges, selected, pairEdges, pairFixed, MllFormula.dual, fixedFrom]))
      have rootRight : DRReach edges (b + 1 + formulaSize l.dual) b := .single (Or.inr (by
        simp [edges, selected, pairEdges, pairFixed, MllFormula.dual, fixedFrom]))
      have rootPar : DRReach edges a b := by
        rcases hroot with rfl | rfl
        · exact (DRReach.single (Or.inl (by simp [edges, selected, pairEdges]))).trans
            ((leftPath (pairSupport_first _ _ _) (pairSupport_second _ _ _)).trans rootLeft)
        · exact (DRReach.single (Or.inl (by simp [edges, selected, pairEdges]))).trans
            ((rightPath (pairSupport_first _ _ _) (pairSupport_second _ _ _)).trans rootRight)
      have toRoot {u : Nat} (hu : pairSupport (.par l r) a b u) : DRReach edges u b := by
        rcases (pairSupport_par l r a b u).mp hu with rfl | rfl | hu | hu
        · exact rootPar
        · exact .refl _
        · exact (leftPath hu (pairSupport_second _ _ _)).trans rootLeft
        · exact (rightPath hu (pairSupport_second _ _ _)).trans rootRight
      intro u hu v hv
      exact (toRoot hu).trans (toRoot hv).symm
    obtain ⟨eduals, tail, hduals, htail, rfl⟩ :=
      (Selected.append_iff
        (xs := choicesFrom (b + 1 + formulaSize l.dual) r.dual ++ choicesFrom (b + 1) l.dual)
        (ys := ((a, a + 1), (a, a + 1 + formulaSize l)) ::
          (choicesFrom (a + 1 + formulaSize l) r ++ choicesFrom (a + 1) l))).mp h
    obtain ⟨edr, edl, hdr, hdl, rfl⟩ :=
      (Selected.append_iff (xs := choicesFrom (b + 1 + formulaSize l.dual) r.dual)
        (ys := choicesFrom (b + 1) l.dual)).mp hduals
    cases htail with
    | left hf =>
      obtain ⟨er, el, hr, hl, rfl⟩ :=
        (Selected.append_iff (xs := choicesFrom (a + 1 + formulaSize l) r)
          (ys := choicesFrom (a + 1) l)).mp hf
      exact body hdr hdl hr hl (Or.inl rfl)
    | right hf =>
      obtain ⟨er, el, hr, hl, rfl⟩ :=
        (Selected.append_iff (xs := choicesFrom (a + 1 + formulaSize l) r)
          (ys := choicesFrom (a + 1) l)).mp hf
      exact body hdr hdl hr hl (Or.inr rfl)

private def EdgesBounded (n : Nat) (edges : List DREdge) : Prop :=
  ∀ u v, (u, v) ∈ edges → u < n ∧ v < n

private def ComponentModel (n : Nat) (components : List Nat) (edges : List DREdge) : Prop :=
  components.length = n ∧ (∀ c ∈ components, c < n) ∧
    ∀ u, u < n → ∀ v, v < n →
      (components.getD u 0 = components.getD v 0 ↔ DRReach edges u v)

private def mergeComponents (components : List Nat) (u v : Nat) : List Nat :=
  let cu := components.getD u 0
  let cv := components.getD v 0
  components.map fun c => if c == cv then cu else c

private def collapseComponents (components : List Nat) : List DREdge → List Nat × Nat
  | [] => (components, 0)
  | (u, v) :: rest =>
    let cu := components.getD u 0
    let cv := components.getD v 0
    if cu = cv then collapseComponents components rest
    else
      let result := collapseComponents (mergeComponents components u v) rest
      (result.1, result.2 + 1)

private theorem DRReach.empty {u v : Nat} (h : DRReach [] u v) : u = v := by
  cases h with
  | refl => rfl
  | step h _ => simp at h

private theorem DRReach.append_left {prev edges : List DREdge} {u v : Nat}
    (h : DRReach prev u v) : DRReach (prev ++ edges) u v :=
  h.mono fun _ h => by simp [List.mem_append, h]

private theorem DRReach.remove_redundant {prev : List DREdge} {a b u v : Nat}
    (hab : DRReach prev a b) (h : DRReach (prev ++ [(a, b)]) u v) : DRReach prev u v := by
  induction h with
  | refl => exact .refl _
  | @step x y z edge _ ih =>
    rcases edge with h | h
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · exact .step (Or.inl h) ih
      · cases h
        exact hab.trans ih
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · exact .step (Or.inr h) ih
      · cases h
        exact hab.symm.trans ih

private theorem DRReach.right_bound {n : Nat} {edges : List DREdge}
    (bounded : EdgesBounded n edges) {u v : Nat} (h : DRReach edges u v) (hu : u < n) : v < n := by
  induction h with
  | refl => exact hu
  | @step x y z edge _ ih =>
    have hy : y < n := by
      rcases edge with h | h
      · exact (bounded _ _ h).2
      · exact (bounded _ _ h).1
    exact ih hy

private theorem getD_range {n i : Nat} (hi : i < n) : (List.range n).getD i 0 = i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi)]
  simp

private theorem ComponentModel.initial (n : Nat) : ComponentModel n (List.range n) [] := by
  refine ⟨List.length_range, ?_, ?_⟩
  · intro c hc
    exact List.mem_range.mp hc
  · intro u hu v hv
    rw [getD_range hu, getD_range hv]
    exact ⟨fun h => h ▸ .refl _, fun h => DRReach.empty h⟩

private theorem getD_mem {components : List Nat} {u : Nat} (hu : u < components.length) :
    components.getD u 0 ∈ components := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
  exact List.getElem_mem hu

private theorem getD_merge {components : List Nat} (u v : Nat) {x : Nat}
    (hx : x < components.length) :
    (mergeComponents components u v).getD x 0 =
      if components.getD x 0 = components.getD v 0 then components.getD u 0
      else components.getD x 0 := by
  simp [mergeComponents, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx]

private theorem merge_state {n : Nat} {components : List Nat} {u v : Nat} {edges : List DREdge}
    (model : ComponentModel n components edges) (hu : u < n) :
    (mergeComponents components u v).length = n ∧
      ∀ c ∈ mergeComponents components u v, c < n := by
  constructor
  · simp [mergeComponents, model.1]
  · intro c hc
    simp only [mergeComponents, List.mem_map] at hc
    obtain ⟨x, hx, rfl⟩ := hc
    split
    · exact model.2.1 _ (getD_mem (by simpa [model.1] using hu))
    · exact model.2.1 _ hx

private theorem merge_same_iff {components : List Nat} {u v x y : Nat}
    (hx : x < components.length) (hy : y < components.length)
    (_hne : components.getD u 0 ≠ components.getD v 0) :
    (mergeComponents components u v).getD x 0 = (mergeComponents components u v).getD y 0 ↔
      components.getD x 0 = components.getD y 0 ∨
        (components.getD x 0 = components.getD u 0 ∧
          components.getD y 0 = components.getD v 0) ∨
        (components.getD x 0 = components.getD v 0 ∧
          components.getD y 0 = components.getD u 0) := by
  rw [getD_merge u v hx, getD_merge u v hy]
  by_cases hxv : components.getD x 0 = components.getD v 0 <;>
    by_cases hyv : components.getD y 0 = components.getD v 0 <;>
    simp only [hxv, hyv, ite_true, ite_false] <;> grind

private theorem ComponentModel.step_same {n : Nat} {components : List Nat} {edges : List DREdge}
    {u v : Nat} (model : ComponentModel n components edges)
    (hu : u < n) (hv : v < n) (same : components.getD u 0 = components.getD v 0) :
    ComponentModel n components (edges ++ [(u, v)]) := by
  refine ⟨model.1, model.2.1, ?_⟩
  intro x hx y hy
  constructor
  · intro hs
    exact ((model.2.2 x hx y hy).mp hs).append_left
  · intro hr
    apply (model.2.2 x hx y hy).mpr
    exact DRReach.remove_redundant ((model.2.2 u hu v hv).mp same) hr

private theorem ComponentModel.step_merge {n : Nat} {components : List Nat} {edges : List DREdge}
    {u v : Nat} (model : ComponentModel n components edges)
    (bounded : EdgesBounded n edges) (hu : u < n) (hv : v < n)
    (different : components.getD u 0 ≠ components.getD v 0) :
    ComponentModel n (mergeComponents components u v) (edges ++ [(u, v)]) := by
  obtain ⟨length, labels⟩ := merge_state model hu
  refine ⟨length, labels, ?_⟩
  intro x hx y hy
  have hx' : x < components.length := by simpa [model.1] using hx
  have hy' : y < components.length := by simpa [model.1] using hy
  rw [merge_same_iff hx' hy' different]
  constructor
  · rintro (same | (⟨xu, yv⟩ | ⟨xv, yu⟩))
    · exact ((model.2.2 x hx y hy).mp same).append_left
    · have xa := (model.2.2 x hx u hu).mp xu
      have yv' := (model.2.2 y hy v hv).mp yv
      exact (xa.append_left.trans (.single (Or.inl (by simp)))).trans yv'.symm.append_left
    · have xb := (model.2.2 x hx v hv).mp xv
      have ya := (model.2.2 y hy u hu).mp yu
      exact (xb.append_left.trans (.single (Or.inr (by simp)))).trans ya.symm.append_left
  · intro reach
    have boundedAll : EdgesBounded n (edges ++ [(u, v)]) := by
      intro a b hab
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hab
      rcases hab with hab | hab
      · exact bounded _ _ hab
      · have ha : a = u := congrArg Prod.fst hab
        have hb : b = v := congrArg Prod.snd hab
        simpa [ha, hb] using And.intro hu hv
    have stepSame {a b : Nat} (ha : a < n) (hb : b < n)
        (edge : (a, b) ∈ edges ++ [(u, v)] ∨ (b, a) ∈ edges ++ [(u, v)]) :
        (mergeComponents components u v).getD a 0 =
          (mergeComponents components u v).getD b 0 := by
      rw [merge_same_iff (by simpa [model.1] using ha) (by simpa [model.1] using hb) different]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at edge
      rcases edge with (h | h) | (h | h)
      · exact Or.inl ((model.2.2 a ha b hb).mpr (.single (Or.inl h)))
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact Or.inr <| Or.inl ⟨rfl, rfl⟩
      · exact Or.inl ((model.2.2 a ha b hb).mpr (.single (Or.inr h)))
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact Or.inr <| Or.inr ⟨rfl, rfl⟩
    induction reach with
    | refl => exact Or.inl rfl
    | @step a b z edge tail ih =>
      have ha : a < n := by
        rcases edge with h | h
        · exact (boundedAll _ _ h).1
        · exact (boundedAll _ _ h).2
      have hb : b < n := by
        rcases edge with h | h
        · exact (boundedAll _ _ h).2
        · exact (boundedAll _ _ h).1
      have hz : z < n := DRReach.right_bound boundedAll tail hb
      apply (merge_same_iff (by simpa [model.1] using ha) (by simpa [model.1] using hz)
        different).mp
      exact (stepSame ha hb edge).trans ((merge_same_iff
        (by simpa [model.1] using hb) (by simpa [model.1] using hz) different).mpr
          (ih hb hz (by simpa [model.1] using hb) (by simpa [model.1] using hz)))

private def classCount (labels components : List Nat) : Nat :=
  labels.countP fun c => components.contains c

private theorem classCount_ext {labels components components' : List Nat}
    (h : ∀ c ∈ labels, components.contains c = components'.contains c) :
    classCount labels components = classCount labels components' := by
  induction labels with
  | nil => rfl
  | cons a labels ih =>
    simp only [classCount, List.countP_cons] at ih ⊢
    rw [h a (by simp), ih (fun c hc => h c (by simp [hc]))]

private theorem classCount_all {labels components : List Nat}
    (h : ∀ c ∈ labels, c ∈ components) : classCount labels components = labels.length := by
  induction labels with
  | nil => rfl
  | cons a labels ih =>
    simp only [classCount, List.countP_cons, List.length_cons] at ih ⊢
    rw [ih (fun c hc => h c (by simp [hc]))]
    have ha : components.contains a = true := List.contains_iff_mem.mpr (h a (by simp))
    rw [ha]
    rfl

private theorem classCount_none {labels components : List Nat}
    (h : ∀ c ∈ labels, c ∉ components) : classCount labels components = 0 := by
  induction labels with
  | nil => rfl
  | cons a labels ih =>
    simp only [classCount, List.countP_cons] at ih ⊢
    rw [ih (fun c hc => h c (by simp [hc]))]
    have ha : components.contains a = false := by
      apply Bool.eq_false_iff.mpr
      intro ha
      exact h a (by simp) (List.contains_iff_mem.mp ha)
    rw [ha]
    rfl

private theorem contains_eq_of_mem_iff {components components' : List Nat} {c : Nat}
    (h : c ∈ components ↔ c ∈ components') : components.contains c = components'.contains c := by
  apply Bool.eq_iff_iff.mpr
  simpa only [List.contains_iff_mem] using h

private theorem merge_contains {components : List Nat} {u v c : Nat}
    (hcu : u < components.length) (hne : components.getD u 0 ≠ components.getD v 0) :
    (mergeComponents components u v).contains c = true ↔
      c ≠ components.getD v 0 ∧ c ∈ components := by
  simp only [List.contains_iff_mem, mergeComponents, List.mem_map]
  constructor
  · rintro ⟨x, hx, hmap⟩
    change (if x == components.getD v 0 then components.getD u 0 else x) = c at hmap
    by_cases hxv : x = components.getD v 0
    · subst x
      rw [beq_self_eq_true] at hmap
      simp only [ite_true] at hmap
      rw [← hmap]
      exact ⟨hne, getD_mem hcu⟩
    · have hxbeq : (x == components.getD v 0) = false := by simpa using hxv
      rw [hxbeq] at hmap
      rw [← hmap]
      exact ⟨hxv, hx⟩
  · rintro ⟨hcv, hc⟩
    refine ⟨c, hc, ?_⟩
    change (if c == components.getD v 0 then components.getD u 0 else c) = c
    have hcbeq : (c == components.getD v 0) = false := by simpa using hcv
    rw [hcbeq]
    rfl

private theorem classCount_merge {labels components : List Nat} {u v : Nat}
    (nodup : labels.Nodup) (hcvLabel : components.getD v 0 ∈ labels)
    (hu : u < components.length) (hcv : components.getD v 0 ∈ components)
    (different : components.getD u 0 ≠ components.getD v 0) :
    classCount labels (mergeComponents components u v) + 1 = classCount labels components := by
  induction labels with
  | nil => simp at hcvLabel
  | cons a labels ih =>
    have nd := List.nodup_cons.mp nodup
    by_cases ha : a = components.getD v 0
    · subst a
      have tail : classCount labels (mergeComponents components u v) =
          classCount labels components := by
        apply classCount_ext
        intro c hc
        have hne : c ≠ components.getD v 0 := by
          intro eq
          subst c
          exact nd.1 hc
        have h := merge_contains (c := c) hu different
        simp only [hne, ne_eq, not_false_eq_true, true_and] at h
        exact contains_eq_of_mem_iff (by simpa only [List.contains_iff_mem] using h)
      simp only [classCount, List.countP_cons] at tail ⊢
      rw [tail]
      have hm : (mergeComponents components u v).contains (components.getD v 0) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        exact (merge_contains hu different).mp h |>.1 rfl
      have hc : components.contains (components.getD v 0) = true := List.contains_iff_mem.mpr hcv
      rw [hm, hc]
      rfl
    · have hmem : components.getD v 0 ∈ labels := by
        rcases List.mem_cons.mp hcvLabel with h | h
        · exact False.elim (ha h.symm)
        · exact h
      have step := ih nd.2 hmem
      have head : (mergeComponents components u v).contains a = components.contains a := by
        have h := merge_contains (c := a) hu different
        simp only [ha, ne_eq, not_false_eq_true, true_and] at h
        exact contains_eq_of_mem_iff (by simpa only [List.contains_iff_mem] using h)
      simp only [classCount, List.countP_cons] at step ⊢
      rw [head]
      omega

private theorem classCount_singleton {labels : List Nat} {x : Nat}
    (nodup : labels.Nodup) (hx : x ∈ labels) : classCount labels [x] = 1 := by
  induction labels with
  | nil => simp at hx
  | cons a labels ih =>
    have nd := List.nodup_cons.mp nodup
    by_cases ha : a = x
    · subst a
      have none : classCount labels [x] = 0 := by
        apply classCount_none
        intro c hc
        simp only [List.mem_singleton]
        intro eq
        subst c
        exact nd.1 hc
      simp only [classCount, List.countP_cons] at none ⊢
      rw [none]
      simp
    · have hmem : x ∈ labels := by
        rcases List.mem_cons.mp hx with h | h
        · exact False.elim (ha h.symm)
        · exact h
      have step := ih nd.2 hmem
      simp only [classCount, List.countP_cons] at step ⊢
      rw [step]
      have head : [x].contains a = false := by simp [ha]
      rw [head]
      rfl

private theorem classCount_constant {labels components : List Nat} {x : Nat}
    (nodup : labels.Nodup) (hxLabel : x ∈ labels) (hx : x ∈ components)
    (constant : ∀ c ∈ components, c = x) : classCount labels components = 1 := by
  rw [classCount_ext (components' := [x]) (by
    intro c _
    apply contains_eq_of_mem_iff
    simp only [List.mem_singleton]
    exact ⟨fun hc => constant c hc, fun hc => hc ▸ hx⟩)]
  exact classCount_singleton nodup hxLabel

private theorem collapse_accepted_le (components : List Nat) (edges : List DREdge) :
    (collapseComponents components edges).2 ≤ edges.length := by
  induction edges generalizing components with
  | nil => exact Nat.le_refl 0
  | cons e edges ih =>
    rcases e with ⟨u, v⟩
    simp only [collapseComponents, List.length_cons]
    split
    · exact Nat.le_trans (ih components) (Nat.le_succ _)
    · have h := ih (mergeComponents components u v)
      omega

private def allSame : List Nat → Bool
  | [] => false
  | c :: cs => cs.all (· == c)

private theorem collapse_invariants {n : Nat} {components : List Nat} {prev edges : List DREdge}
    (model : ComponentModel n components prev) (boundedPrev : EdgesBounded n prev)
    (bounded : EdgesBounded n edges) :
    let result := collapseComponents components edges
    ComponentModel n result.1 (prev ++ edges) ∧
      classCount (List.range n) result.1 + result.2 = classCount (List.range n) components := by
  induction edges generalizing components prev with
  | nil =>
    simp only [collapseComponents, List.append_nil, Nat.add_zero]
    exact ⟨model, True.intro⟩
  | cons e edges ih =>
    rcases e with ⟨u, v⟩
    have hu : u < n := (bounded u v (by simp : (u, v) ∈ (u, v) :: edges)).1
    have hv : v < n := (bounded u v (by simp : (u, v) ∈ (u, v) :: edges)).2
    have boundedTail : EdgesBounded n edges := by
      intro a b h
      exact bounded a b (by simp [h])
    have boundedStep : EdgesBounded n (prev ++ [(u, v)]) := by
      intro a b h
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · exact boundedPrev _ _ h
      · have ha : a = u := congrArg Prod.fst h
        have hb : b = v := congrArg Prod.snd h
        simpa [ha, hb] using And.intro hu hv
    by_cases same : components.getD u 0 = components.getD v 0
    · simp only [collapseComponents, same, ite_true]
      have step := model.step_same hu hv same
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        ih step boundedStep boundedTail
    · simp only [collapseComponents, same, ite_false]
      have step := model.step_merge boundedPrev hu hv same
      have next := ih step boundedStep boundedTail
      have hu' : u < components.length := by simpa [model.1] using hu
      have hcv : components.getD v 0 ∈ components := getD_mem (by simpa [model.1] using hv)
      have hcvLabel : components.getD v 0 ∈ List.range n :=
        List.mem_range.mpr (model.2.1 _ hcv)
      have count := classCount_merge (labels := List.range n) List.nodup_range hcvLabel hu' hcv same
      dsimp only at next ⊢
      rw [List.append_assoc] at next
      exact ⟨next.1, by omega⟩

private theorem switchingIsTree_cons_same {components : List Nat} {u v : Nat} {edges : List DREdge}
    (same : components.getD u 0 = components.getD v 0) :
    switchingIsTree components ((u, v) :: edges) = false := by
  unfold switchingIsTree
  change ((components.getD u 0 != components.getD v 0) &&
    switchingIsTree (mergeComponents components u v) edges) = false
  have h : (components.getD u 0 != components.getD v 0) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact (bne_iff_ne.mp h) same
  rw [h]
  rfl

private theorem switchingIsTree_cons_merge {components : List Nat} {u v : Nat} {edges : List DREdge}
    (different : components.getD u 0 ≠ components.getD v 0) :
    switchingIsTree components ((u, v) :: edges) =
      switchingIsTree (mergeComponents components u v) edges := by
  rw [switchingIsTree]
  change ((components.getD u 0 != components.getD v 0) &&
    switchingIsTree (mergeComponents components u v) edges) = _
  have h : (components.getD u 0 != components.getD v 0) = true := bne_iff_ne.mpr different
  rw [h]
  simp only [Bool.true_and]

private theorem switchingIsTree_collapse (components : List Nat) (edges : List DREdge) :
    switchingIsTree components edges = true ↔
      allSame (collapseComponents components edges).1 = true ∧
        (collapseComponents components edges).2 = edges.length := by
  induction edges generalizing components with
  | nil =>
    cases components <;> simp [switchingIsTree, collapseComponents, allSame]
  | cons e edges ih =>
    rcases e with ⟨u, v⟩
    by_cases same : components.getD u 0 = components.getD v 0
    · have le := collapse_accepted_le components edges
      rw [switchingIsTree_cons_same same]
      simp only [Bool.false_eq_true, collapseComponents, same, ite_true, List.length_cons,
        false_iff]
      intro h
      have hk := h.2
      omega
    · rw [switchingIsTree_cons_merge same, ih]
      simp only [collapseComponents, same, ite_false, List.length_cons]
      constructor
      · intro h
        exact ⟨h.1, by omega⟩
      · intro h
        exact ⟨h.1, by omega⟩

private theorem allSame_classCount {n : Nat} {components : List Nat} {edges : List DREdge}
    (model : ComponentModel n components edges) (hn : 0 < n) (same : allSame components = true) :
    classCount (List.range n) components = 1 := by
  cases components with
  | nil =>
    have h := model.1
    simp only [List.length_nil] at h
    omega
  | cons x xs =>
    simp only [allSame, List.all_eq_true] at same
    apply classCount_constant List.nodup_range
      (List.mem_range.mpr (model.2.1 x (by simp))) (by simp)
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · rfl
    · exact beq_iff_eq.mp (same c hc)

private theorem switchingIsTree_of_connected {n : Nat} {edges : List DREdge}
    (hn : 0 < n) (bounded : EdgesBounded n edges) (count : edges.length + 1 = n)
    (connected : ∀ u, u < n → ∀ v, v < n → DRReach edges u v) :
    switchingIsTree (List.range n) edges = true := by
  let result := collapseComponents (List.range n) edges
  have inv := collapse_invariants (ComponentModel.initial n)
    (by intro u v h; contradiction) bounded
  dsimp only [List.nil_append] at inv
  have same : allSame result.1 = true := by
    have len : result.1.length = n := inv.1.1
    have hn' : 0 < result.1.length := by omega
    cases h : result.1 with
    | nil => simp [h] at hn'
    | cons x xs =>
      simp only [allSame, List.all_eq_true]
      intro c hc
      have hc' : c ∈ x :: xs := by simp [hc]
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hc'
      have hiN : i < n := by
        have len' : (x :: xs).length = n := by rw [← h]; exact len
        have hi' : i < (x :: xs).length := hi
        omega
      have reach := connected 0 hn i hiN
      have labels := (inv.1.2.2 0 hn i hiN).mpr reach
      rw [h] at labels
      have zero : (x :: xs).getD 0 0 = x := rfl
      rw [zero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        Option.getD_some, hget] at labels
      exact beq_iff_eq.mpr labels.symm
  have classes := allSame_classCount inv.1 hn same
  have initialClasses : classCount (List.range n) (List.range n) = n := by
    simpa using classCount_all (labels := List.range n) (components := List.range n) (fun _ h => h)
  rw [classes, initialClasses] at inv
  apply (switchingIsTree_collapse (List.range n) edges).mpr
  exact ⟨same, by omega⟩

private theorem DRReach.perm {edges edges' : List DREdge} {u v : Nat}
    (perm : edges.Perm edges') (h : DRReach edges u v) : DRReach edges' u v :=
  h.mono fun _ he => perm.mem_iff.mp he

private theorem allSwitchings_of_connected {n : Nat} {choices : List (DREdge × DREdge)}
    {base : List DREdge} (hn : 0 < n)
    (bounded : ∀ selected, Selected choices selected → EdgesBounded n (selected ++ base))
    (count : ∀ selected, Selected choices selected → (selected ++ base).length + 1 = n)
    (connected : ∀ selected, Selected choices selected →
      ∀ u, u < n → ∀ v, v < n → DRReach (selected ++ base) u v) :
    allSwitchings n base choices = true := by
  induction choices generalizing base with
  | nil =>
    apply switchingIsTree_of_connected hn (bounded [] .nil) (count [] .nil)
    intro u hu v hv
    simpa using connected [] .nil u hu v hv
  | cons choice choices ih =>
    rcases choice with ⟨left, right⟩
    simp only [allSwitchings, Bool.and_eq_true_iff]
    constructor
    · apply ih
      · intro selected h
        have perm : (selected ++ left :: base).Perm (left :: (selected ++ base)) :=
          List.perm_middle
        have hb := bounded (left :: selected) (.left h)
        intro u v huv
        exact hb u v (perm.mem_iff.mp huv)
      · intro selected h
        have hc := count (left :: selected) (.left h)
        simp only [List.length_append, List.length_cons] at hc ⊢
        omega
      · intro selected h u hu v hv
        have perm : (selected ++ left :: base).Perm (left :: (selected ++ base)) :=
          List.perm_middle
        exact DRReach.perm perm.symm (connected (left :: selected) (.left h) u hu v hv)
    · apply ih
      · intro selected h
        have perm : (selected ++ right :: base).Perm (right :: (selected ++ base)) :=
          List.perm_middle
        have hb := bounded (right :: selected) (.right h)
        intro u v huv
        exact hb u v (perm.mem_iff.mp huv)
      · intro selected h
        have hc := count (right :: selected) (.right h)
        simp only [List.length_append, List.length_cons] at hc ⊢
        omega
      · intro selected h u hu v hv
        have perm : (selected ++ right :: base).Perm (right :: (selected ++ base)) :=
          List.perm_middle
        exact DRReach.perm perm.symm (connected (right :: selected) (.right h) u hu v hv)

private def VertexInBox (start size u : Nat) : Prop := start ≤ u ∧ u < start + size
private def EdgeInBox (start size : Nat) (e : DREdge) : Prop :=
  VertexInBox start size e.1 ∧ VertexInBox start size e.2
private def EdgesInBox (start size : Nat) (edges : List DREdge) : Prop :=
  ∀ e ∈ edges, EdgeInBox start size e
private def ChoicesInBox (start size : Nat) (choices : List (DREdge × DREdge)) : Prop :=
  ∀ e ∈ choices, EdgeInBox start size e.1 ∧ EdgeInBox start size e.2

private theorem EdgeInBox.weaken {start size start' size' : Nat} {e : DREdge}
    (h : EdgeInBox start size e) (hs : start' ≤ start) (hn : start + size ≤ start' + size') :
    EdgeInBox start' size' e := by
  obtain ⟨⟨hu, hu'⟩, ⟨hv, hv'⟩⟩ := h
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private theorem leavesFrom_inBox {α : Type} (start : Nat) (f : MllFormula α) :
    ∀ u ∈ leavesFrom start f, VertexInBox start (formulaSize f) u := by
  induction f generalizing start with
  | pos _ | neg _ =>
    intro u h
    simp only [leavesFrom, List.mem_singleton] at h
    subst u
    exact ⟨Nat.le_refl _, by simp [formulaSize, MllFormula.leaves, MllFormula.gates]⟩
  | tensor l r ihl ihr =>
    rw [formulaSize_tensor]
    intro u h
    simp only [leavesFrom, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨hl, hu⟩ := ihl (start + 1) u h
      exact ⟨by omega, by omega⟩
    · obtain ⟨hl, hu⟩ := ihr (start + 1 + formulaSize l) u h
      exact ⟨by omega, by omega⟩
  | par l r ihl ihr =>
    rw [formulaSize_par]
    intro u h
    simp only [leavesFrom, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨hl, hu⟩ := ihl (start + 1) u h
      exact ⟨by omega, by omega⟩
    · obtain ⟨hl, hu⟩ := ihr (start + 1 + formulaSize l) u h
      exact ⟨by omega, by omega⟩

private theorem fixedFrom_inBox {α : Type} (start : Nat) (f : MllFormula α) :
    EdgesInBox start (formulaSize f) (fixedFrom start f) := by
  induction f generalizing start with
  | pos _ | neg _ => intro e h; contradiction
  | tensor l r ihl ihr =>
    rw [formulaSize_tensor]
    intro e h
    simp only [fixedFrom, List.mem_cons, List.mem_append] at h
    rcases h with h | h | h | h
    · subst e
      exact ⟨⟨Nat.le_refl _, by have := formulaSize_pos l; omega⟩,
        ⟨by omega, by have := formulaSize_pos l; omega⟩⟩
    · subst e
      exact ⟨⟨Nat.le_refl _, by have := formulaSize_pos r; omega⟩,
        ⟨by omega, by have := formulaSize_pos r; omega⟩⟩
    · obtain ⟨⟨hl, hu⟩, ⟨hr, hv⟩⟩ := ihr (start + 1 + formulaSize l) e h
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · obtain ⟨⟨hl, hu⟩, ⟨hr, hv⟩⟩ := ihl (start + 1) e h
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  | par l r ihl ihr =>
    rw [formulaSize_par]
    intro e h
    simp only [fixedFrom, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨⟨hl, hu⟩, ⟨hr, hv⟩⟩ := ihr (start + 1 + formulaSize l) e h
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · obtain ⟨⟨hl, hu⟩, ⟨hr, hv⟩⟩ := ihl (start + 1) e h
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private theorem choicesFrom_inBox {α : Type} (start : Nat) (f : MllFormula α) :
    ChoicesInBox start (formulaSize f) (choicesFrom start f) := by
  induction f generalizing start with
  | pos _ | neg _ => intro e h; contradiction
  | tensor l r ihl ihr =>
    rw [formulaSize_tensor]
    intro e h
    simp only [choicesFrom, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨he₁, he₂⟩ := ihr (start + 1 + formulaSize l) e h
      exact ⟨he₁.weaken (by omega) (by omega), he₂.weaken (by omega) (by omega)⟩
    · obtain ⟨he₁, he₂⟩ := ihl (start + 1) e h
      exact ⟨he₁.weaken (by omega) (by omega), he₂.weaken (by omega) (by omega)⟩
  | par l r ihl ihr =>
    rw [formulaSize_par]
    intro e h
    simp only [choicesFrom, List.mem_cons, List.mem_append] at h
    rcases h with h | h | h
    · subst e
      have hl := formulaSize_pos l
      have hr := formulaSize_pos r
      simp only [EdgeInBox, VertexInBox]
      exact ⟨by refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega,
        by refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega⟩
    · obtain ⟨he₁, he₂⟩ := ihr (start + 1 + formulaSize l) e h
      exact ⟨he₁.weaken (by omega) (by omega), he₂.weaken (by omega) (by omega)⟩
    · obtain ⟨he₁, he₂⟩ := ihl (start + 1) e h
      exact ⟨he₁.weaken (by omega) (by omega), he₂.weaken (by omega) (by omega)⟩

private theorem selected_inBox {start size : Nat} {choices : List (DREdge × DREdge)}
    {selected : List DREdge} (h : Selected choices selected)
    (box : ChoicesInBox start size choices) : EdgesInBox start size selected := by
  induction h with
  | nil => intro e h; contradiction
  | @left left right choices rest h ih =>
    have root := box (left, right) (List.mem_cons_self)
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact root.1
    · exact ih (fun c hc => box c (List.mem_cons_of_mem _ hc)) e he
  | @right left right choices rest h ih =>
    have root := box (left, right) (List.mem_cons_self)
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact root.2
    · exact ih (fun c hc => box c (List.mem_cons_of_mem _ hc)) e he

private theorem zip_inBox {a b : Nat} {size₁ size₂ : Nat} {xs ys : List Nat}
    (hx : ∀ u ∈ xs, VertexInBox a size₁ u) (hy : ∀ v ∈ ys, VertexInBox b size₂ v) :
    ∀ e ∈ xs.zip ys, VertexInBox a size₁ e.1 ∧ VertexInBox b size₂ e.2 := by
  induction xs generalizing ys with
  | nil => intro e h; contradiction
  | cons x xs ih =>
    cases ys with
    | nil => intro e h; contradiction
    | cons y ys =>
      intro e h
      simp only [List.zip] at h
      rcases List.mem_cons.mp h with heq | htail
      · rw [heq]
        exact ⟨hx x (List.mem_cons_self), hy y (List.mem_cons_self)⟩
      · exact ih (fun u hu => hx u (List.mem_cons_of_mem _ hu))
          (fun v hv => hy v (List.mem_cons_of_mem _ hv)) e htail

private theorem pairWires_length {α : Type} (f : MllFormula α) (a b : Nat) :
    (pairWires f a b).length = f.leaves := by
  simp [pairWires, List.length_zip, leavesFrom_length, MllFormula.dual_leaves]

private theorem pairChoices_inBox {α : Type} (f : MllFormula α) :
    ChoicesInBox 0 (formulaSize f + formulaSize f.dual)
      (pairChoices f 0 (formulaSize f)) := by
  intro e h
  simp only [pairChoices, List.mem_append] at h
  rcases h with h | h
  · obtain ⟨he₁, he₂⟩ := choicesFrom_inBox (formulaSize f) f.dual e h
    exact ⟨he₁.weaken (by omega) (by omega), he₂.weaken (by omega) (by omega)⟩
  · obtain ⟨he₁, he₂⟩ := choicesFrom_inBox 0 f e h
    exact ⟨he₁.weaken (by omega) (by omega), he₂.weaken (by omega) (by omega)⟩

private theorem pairWires_inBox {α : Type} (f : MllFormula α) :
    EdgesInBox 0 (formulaSize f + formulaSize f.dual) (pairWires f 0 (formulaSize f)) := by
  intro e h
  obtain ⟨he₁, he₂⟩ := zip_inBox
    (leavesFrom_inBox 0 f) (leavesFrom_inBox (formulaSize f) f.dual) e h
  exact ⟨⟨Nat.zero_le _, Nat.lt_of_lt_of_le he₁.2
      (by simp)⟩,
    ⟨Nat.zero_le _, by simpa only [Nat.zero_add] using he₂.2⟩⟩

private theorem pairFixed_inBox {α : Type} (f : MllFormula α) :
    EdgesInBox 0 (formulaSize f + formulaSize f.dual) (pairFixed f 0 (formulaSize f)) := by
  intro e h
  simp only [pairFixed, List.mem_append] at h
  rcases h with h | h
  · exact (fixedFrom_inBox (formulaSize f) f.dual e h).weaken (by omega) (by omega)
  · exact (fixedFrom_inBox 0 f e h).weaken (by omega) (by omega)

private theorem pair_edges_bounded {α : Type} (f : MllFormula α) {selected : List DREdge}
    (h : Selected (pairChoices f 0 (formulaSize f)) selected) :
    EdgesBounded (formulaSize f + formulaSize f.dual)
      (selected ++ pairWires f 0 (formulaSize f) ++ pairFixed f 0 (formulaSize f)) := by
  have selectedBox := selected_inBox h (pairChoices_inBox f)
  have wiresBox := pairWires_inBox f
  have fixedBox := pairFixed_inBox f
  intro u v huv
  simp only [List.mem_append] at huv
  rcases huv with (huv | huv) | huv
  · have he := selectedBox (u, v) huv
    exact ⟨by simpa using he.1.2, by simpa using he.2.2⟩
  · have he := wiresBox (u, v) huv
    exact ⟨by simpa using he.1.2, by simpa using he.2.2⟩
  · have he := fixedBox (u, v) huv
    exact ⟨by simpa using he.1.2, by simpa using he.2.2⟩

private theorem pair_edges_count {α : Type} (f : MllFormula α) {selected : List DREdge}
    (h : Selected (pairChoices f 0 (formulaSize f)) selected) :
    (selected ++ pairWires f 0 (formulaSize f) ++ pairFixed f 0 (formulaSize f)).length + 1 =
      formulaSize f + formulaSize f.dual := by
  have hs := h.length
  have hg := f.tensor_add_par_eq_gates
  have hl := f.gates_add_one
  simp only [List.length_append, hs, pairWires_length, pairChoices, pairFixed,
    choicesFrom_length, fixedFrom_length, formulaSize_dual, MllFormula.dual_parCount,
    MllFormula.dual_tensorCount]
  simp only [formulaSize]
  omega

private theorem pair_support_of_bound {α : Type} (f : MllFormula α) {u : Nat}
    (hu : u < formulaSize f + formulaSize f.dual) : pairSupport f 0 (formulaSize f) u := by
  by_cases h : u < formulaSize f
  · exact Or.inl ⟨Nat.zero_le _, by simpa using h⟩
  · exact Or.inr ⟨by omega, by omega⟩

private theorem eta_allSwitchings {α : Type} (f : MllFormula α) :
    allSwitchings (formulaSize f + formulaSize f.dual)
      (pairWires f 0 (formulaSize f) ++ pairFixed f 0 (formulaSize f))
      (pairChoices f 0 (formulaSize f)) = true := by
  apply allSwitchings_of_connected
    (by have := formulaSize_pos f; omega)
  · intro selected h
    simpa only [List.append_assoc] using pair_edges_bounded f h
  · intro selected h
    simpa only [List.append_assoc] using pair_edges_count f h
  · intro selected h u hu v hv
    simpa only [pairEdges, List.append_assoc] using
      pairConnected f 0 (formulaSize f) h u (pair_support_of_bound f hu)
        v (pair_support_of_bound f hv)

private def etaGraph {α : Type} (f : MllFormula α) : DRGraph :=
  [f, f.dual].foldl DRGraph.addFormula {}

private theorem etaGraph_next {α : Type} (f : MllFormula α) :
    (etaGraph f).next = formulaSize f + formulaSize f.dual := by
  simp [etaGraph, DRGraph.addFormula_spec]

private theorem etaGraph_fixed {α : Type} (f : MllFormula α) :
    (etaGraph f).fixed = pairFixed f 0 (formulaSize f) := by
  simp [etaGraph, DRGraph.addFormula_spec, pairFixed]

private theorem etaGraph_choices {α : Type} (f : MllFormula α) :
    (etaGraph f).choices = pairChoices f 0 (formulaSize f) := by
  simp [etaGraph, DRGraph.addFormula_spec, pairChoices]

private theorem etaGraph_leaves {α : Type} (f : MllFormula α) :
    (etaGraph f).leavesRev.reverse =
      leavesFrom 0 f ++ leavesFrom (formulaSize f) f.dual := by
  simp [etaGraph, DRGraph.addFormula_spec, List.reverse_append]

private theorem eta_mate_head_early {α : Type} (f : MllFormula α) {i : Nat}
    (hi : i < f.leaves) : (etaIdentity f).mate i = f.leaves + i := by
  simp [mate, etaIdentity, List.getElem?_append_left, hi, Nat.add_comm]

private theorem eta_mate_tail_early {α : Type} (f : MllFormula α) {i : Nat}
    (hi : i < f.leaves) : (etaIdentity f).mate (f.leaves + i) = i := by
  simp [mate, etaIdentity, hi]

private theorem eta_left_read {α : Type} (f : MllFormula α) {i : Nat}
    (hi : i < f.leaves) :
    (leavesFrom 0 f ++ leavesFrom (formulaSize f) f.dual).getD i 0 =
      (leavesFrom 0 f).getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, leavesFrom_length, hi]

private theorem eta_right_read {α : Type} (f : MllFormula α) (i : Nat) :
    (leavesFrom 0 f ++ leavesFrom (formulaSize f) f.dual).getD (f.leaves + i) 0 =
      (leavesFrom (formulaSize f) f.dual).getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, leavesFrom_length]

private theorem zip_eq_range_map {xs ys : List Nat} (h : xs.length = ys.length) :
    xs.zip ys = (List.range xs.length).map fun i => (xs.getD i 0, ys.getD i 0) := by
  apply List.ext_getElem
  · simp [List.length_zip, h]
  · intro i hi hj
    have hix : i < xs.length := by simpa [List.length_zip, h] using hi
    have hiy : i < ys.length := by omega
    simp only [List.getElem_zip, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hix,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiy]
    rfl

private theorem eta_first_wires {α : Type} (f : MllFormula α) {xs : List Nat}
    (hx : ∀ i ∈ xs, i < f.leaves) :
    xs.filterMap (fun i =>
      let j := (etaIdentity f).mate i
      if i < j then some
        ((leavesFrom 0 f ++ leavesFrom (formulaSize f) f.dual).getD i 0,
          (leavesFrom 0 f ++ leavesFrom (formulaSize f) f.dual).getD j 0)
      else none) =
    xs.map fun i => ((leavesFrom 0 f).getD i 0,
      (leavesFrom (formulaSize f) f.dual).getD i 0) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have hi : i < f.leaves := hx i (by simp)
    simp only [List.filterMap_cons, List.map_cons]
    rw [eta_mate_head_early f hi]
    have hlt : i < f.leaves + i := by have := f.leaves_pos; omega
    simp only [hlt, ite_true]
    rw [eta_left_read f hi, eta_right_read]
    congr 1
    exact ih (fun j hj => hx j (by simp [hj]))

private theorem eta_second_wires {α : Type} (f : MllFormula α) {xs : List Nat}
    (hx : ∀ i ∈ xs, i < f.leaves) :
    (xs.map (fun i => f.leaves + i)).filterMap (fun i =>
      let j := (etaIdentity f).mate i
      if i < j then some
        ((leavesFrom 0 f ++ leavesFrom (formulaSize f) f.dual).getD i 0,
          (leavesFrom 0 f ++ leavesFrom (formulaSize f) f.dual).getD j 0)
      else none) = [] := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have hi : i < f.leaves := hx i (by simp)
    simp only [List.map_cons, List.filterMap_cons]
    rw [eta_mate_tail_early f hi]
    have hnot : ¬ f.leaves + i < i := by omega
    simp only [hnot, ite_false]
    exact ih (fun j hj => hx j (by simp [hj]))

private theorem eta_wires {α : Type} (f : MllFormula α) :
    (List.range (f.leaves + f.leaves)).filterMap (fun i =>
      let j := (etaIdentity f).mate i
      if i < j then some
        ((leavesFrom 0 f ++ leavesFrom (formulaSize f) f.dual).getD i 0,
          (leavesFrom 0 f ++ leavesFrom (formulaSize f) f.dual).getD j 0)
      else none) = pairWires f 0 (formulaSize f) := by
  rw [List.range_add]
  simp only [List.filterMap_append]
  rw [eta_first_wires f (fun _ h => List.mem_range.mp h),
    eta_second_wires f (fun _ h => List.mem_range.mp h), List.append_nil]
  have hlen : (leavesFrom 0 f).length = (leavesFrom (formulaSize f) f.dual).length := by
    rw [leavesFrom_length, leavesFrom_length, MllFormula.dual_leaves]
  simpa only [pairWires, leavesFrom_length] using (zip_eq_range_map hlen).symm

private theorem eta_leaves_length {α : Type} (f : MllFormula α) :
    (leavesFrom 0 f ++ leavesFrom (formulaSize f) f.dual).length = f.leaves + f.leaves := by
  simp [leavesFrom_length, MllFormula.dual_leaves]

private theorem eta_partner_length_early {α : Type} (f : MllFormula α) :
    (etaIdentity f).partner.length = f.leaves + f.leaves := by
  simp [etaIdentity]

private theorem eta_matching_guard {α : Type} (f : MllFormula α) :
    (List.range (f.leaves + f.leaves)).all (fun i =>
      let j := (etaIdentity f).mate i
      j < f.leaves + f.leaves && j != i && (etaIdentity f).mate j == i) = true := by
  rw [List.all_eq_true]
  intro i hi
  dsimp only
  have hiN : i < f.leaves + f.leaves := List.mem_range.mp hi
  by_cases h : i < f.leaves
  · rw [eta_mate_head_early f h, eta_mate_tail_early f h]
    have hn := f.leaves_pos
    simp [show f.leaves + i < f.leaves + f.leaves by omega] <;> omega
  · let k := i - f.leaves
    have hk : k < f.leaves := by dsimp [k]; omega
    have he : i = f.leaves + k := by dsimp [k]; omega
    rw [he, eta_mate_tail_early f hk, eta_mate_head_early f hk]
    have hn := f.leaves_pos
    simp [show k < f.leaves + f.leaves by omega] <;> omega

/-- For every formula `ψ`, the executable `checkDanosRegnier` accepts the
    identity net `etaIdentity ψ`. This concerns identity nets only: it is not
    shown that `fig7SpliceHead` sends accepted nets to accepted nets. -/
theorem etaIdentity_danosRegnier {α : Type} (ψ : MllFormula α) :
    checkDanosRegnier (etaIdentity ψ) = true := by
  simp only [checkDanosRegnier]
  rw [show (etaIdentity ψ).conclusions = [ψ, ψ.dual] from rfl]
  rw [show [ψ, ψ.dual].foldl DRGraph.addFormula {} = etaGraph ψ from rfl]
  rw [etaGraph_leaves, eta_leaves_length, eta_matching_guard, eta_wires,
    eta_partner_length_early, beq_self_eq_true, etaGraph_next, etaGraph_fixed,
    etaGraph_choices]
  simp only [Bool.true_and]
  exact eta_allSwitchings ψ

/-! ### General Water-Lock Theorem for Fontana's Figure 7 Rule -/


structure Site (f : MllFormula α) (g : Forest α) (a : ProofNetMol α) : Prop where
  wf : WellFormed a
  head : a.conclusions = f :: g
  exits : head_exits a f.leaves

theorem Site.size {f : MllFormula α} {g : Forest α} {a : ProofNetMol α}
    (s : Site f g a) : a.partner.length = f.leaves + width g := by
  rw [s.wf.1, s.head, width_cons]

theorem Site.edge {f : MllFormula α} {g : Forest α} {a : ProofNetMol α}
    (s : Site f g a) {i : Nat} (hi : i < f.leaves + width g) :
    a.mate i < f.leaves + width g ∧ a.mate (a.mate i) = i ∧ a.mate i ≠ i ∧
    a.lit (a.mate i) = (a.lit i).map dualLit := by
  simpa only [s.head, width_cons] using s.wf.2 ⟨i, by simpa [s.head] using hi⟩

theorem Site.fire [DecidableEq α] {f : MllFormula α} {g d : Forest α} {a b : ProofNetMol α}
    (s : Site f g a) (t : Site f.dual d b) :
    fig7SpliceHead f a b = some (primary f.leaves g d a b, etaIdentity f) := by
  have he := t.exits
  rw [MllFormula.dual_leaves] at he
  simp [fig7SpliceHead, s.head, t.head, s.wf, t.wf, s.exits, he]

theorem Site.headLit {f : MllFormula α} {g : Forest α} {a : ProofNetMol α}
    (s : Site f g a) {i : Nat} (hi : i < f.leaves) :
    a.lit i = f.leafList[i]? := by
  simp [lit, s.head, literals, List.getElem?_append_left, MllFormula.leafList_length, hi]

theorem Site.tailLit {f : MllFormula α} {g : Forest α} {a : ProofNetMol α}
    (s : Site f g a) (i : Nat) :
    a.lit (f.leaves + i) = (literals g)[i]? := by
  simp [lit, s.head, literals, List.getElem?_append_right, MllFormula.leafList_length]

theorem primary_left {n : Nat} {g d : Forest α} {a b : ProofNetMol α} {i : Nat}
    (hi : i < width g) :
    (primary n g d a b).mate i =
      if a.mate (n+i) < n then width g + (b.mate (a.mate (n+i)) - n)
      else a.mate (n+i) - n := by
  change (tabulate _ _).getD i 0 = _
  rw [tabulate_read _ _ (by omega : i < width g + width d)]
  simp [spliceMate, hi]

theorem primary_right {n : Nat} {g d : Forest α} {a b : ProofNetMol α} {i : Nat}
    (hi : i < width d) :
    (primary n g d a b).mate (width g + i) =
      if b.mate (n+i) < n then a.mate (b.mate (n+i)) - n
      else width g + (b.mate (n+i) - n) := by
  change (tabulate _ _).getD (width g+i) 0 = _
  rw [tabulate_read _ _ (by omega : width g+i < width g + width d)]
  simp [spliceMate, show ¬ width g + i < width g by omega]

private theorem lit_no_fixed (x : α × Bool) : dualLit x ≠ x := by
  rcases x with ⟨x, b⟩
  cases b <;> simp [dualLit]

private theorem wf_of_edges {m : ProofNetMol α} (hl : m.partner.length = width m.conclusions)
    (h : ∀ i, i < width m.conclusions → m.mate i < width m.conclusions ∧
      m.mate (m.mate i) = i ∧ m.lit (m.mate i) = (m.lit i).map dualLit) : m.WellFormed := by
  refine ⟨hl, fun ⟨i, hi⟩ => ?_⟩
  obtain ⟨hb, hinv, hd⟩ := h i hi
  refine ⟨hb, hinv, ?_, hd⟩
  intro he
  rw [he] at hd
  have hlt : i < (literals m.conclusions).length := by simpa using hi
  simp [lit, List.getElem?_eq_getElem hlt] at hd
  exact lit_no_fixed _ hd.symm

@[simp] private theorem dualLit_twice (x : Option (α × Bool)) :
    (x.map dualLit).map dualLit = x := by
  cases x with
  | none => rfl
  | some v => cases v with | mk a b => cases b <;> rfl

theorem primary_wellFormed {f : MllFormula α} {g d : Forest α} {a b : ProofNetMol α}
    (s : Site f g a) (t : Site f.dual d b) : (primary f.leaves g d a b).WellFormed := by
  let n := f.leaves
  let p := primary n g d a b
  have ae := @s.edge
  have be := @t.edge
  have bx := t.exits
  have bt := t.tailLit
  rw [MllFormula.dual_leaves] at be bx bt
  have lapp : literals (g++d) = literals g ++ literals d := List.flatMap_append ..
  have leftLit {i : Nat} (hi : i < width g) : p.lit i = a.lit (n+i) := by
    rw [s.tailLit]; simp [p, primary, lit, lapp, List.getElem?_append_left, hi]
  have rightLit (i : Nat) : p.lit (width g+i) = b.lit (n+i) := by
    rw [bt]; simp [p, primary, lit, lapp, List.getElem?_append_right]
  have heads {k : Nat} (hk : k < n) : b.lit k = (a.lit k).map dualLit := by
    rw [s.headLit hk, t.headLit (by simpa [MllFormula.dual_leaves] using hk)]
    rw [MllFormula.leafList_dual, List.getElem?_map]; rfl
  -- A cross-boundary edge joins the two old neighbours of the same cut leaf.
  have cross {k i j : Nat} (hk : k < n) (hi : i < width g) (hj : j < width d)
      (ha : a.mate k = n+i) (hb : b.mate k = n+j) :
      p.mate i = width g+j ∧ p.mate (width g+j) = i ∧
      p.lit (width g+j) = (p.lit i).map dualLit := by
    obtain ⟨_, hai, _, hal⟩ := ae (i := k) (by omega)
    obtain ⟨_, hbi, _, hbl⟩ := be (i := k) (by omega)
    rw [ha] at hai hal
    rw [hb] at hbi hbl
    refine ⟨?_, ?_, ?_⟩
    · simp [p, primary_left hi, hai, hk, hb]
    · simp [p, primary_right hj, hbi, hk, ha]
    · rw [rightLit, leftLit hi, hbl, hal, heads hk]
  apply wf_of_edges (by simp [primary])
  change ∀ i, i < width (g ++ d) → p.mate i < width (g ++ d) ∧ _
  simp only [width_append]
  intro u hu
  by_cases hi : u < width g
  · let k := a.mate (n+u)
    obtain ⟨kb, inv, _, pol⟩ := ae (i := n+u) (by omega)
    change a.mate k = n+u at inv
    by_cases hk : k < n
    · have exitB := bx ⟨k,hk⟩
      have boundB := (be (i := k) (by omega)).1
      let j := b.mate k - n
      have hb : b.mate k = n+j := by dsimp [j]; change n ≤ b.mate k at exitB; omega
      obtain ⟨hp,hq,hd⟩ := cross hk hi (j := j) (by omega) inv hb
      rw [hp]; exact ⟨by omega,hq,hd⟩
    · let j := k-n
      have ek : k = n+j := by dsimp [j]; omega
      have hj : j < width g := by change k < n + width g at kb; omega
      have hp : p.mate u = j := by simp [p, primary_left hi, ← show k = a.mate (n+u) from rfl, hk, j]
      rw [hp]
      refine ⟨by omega, ?_, ?_⟩
      · rw [primary_left hj, ← ek, inv]; split <;> omega
      · rw [leftLit hj, leftLit hi, ← ek]; exact pol
  · let i := u-width g
    have eu : u = width g+i := by dsimp [i]; omega
    have hi' : i < width d := by omega
    rw [eu]
    let k := b.mate (n+i)
    obtain ⟨kb, inv, _, pol⟩ := be (i := n+i) (by omega)
    change b.mate k = n+i at inv
    by_cases hk : k < n
    · have exitA := s.exits ⟨k,hk⟩
      have boundA := (ae (i := k) (by omega)).1
      let j := a.mate k - n
      have ha : a.mate k = n+j := by dsimp [j]; change n ≤ a.mate k at exitA; omega
      obtain ⟨hp,hq,hd⟩ := cross hk (i := j) (by omega) hi' ha inv
      rw [hq]
      refine ⟨by omega,hp,?_⟩
      change p.lit j = (p.lit (width g+i)).map dualLit
      rw [hd, dualLit_twice]
    · let j := k-n
      have ek : k = n+j := by dsimp [j]; omega
      have hj : j < width d := by change k < n + width d at kb; omega
      have hp : p.mate (width g+i) = width g+j := by
        simp [p, primary_right hi', ← show k = b.mate (n+i) from rfl, hk, j]
      rw [hp]
      refine ⟨by omega, ?_, ?_⟩
      · rw [primary_right hj, ← ek, inv]; split <;> omega
      · rw [rightLit, rightLit, ← ek]; exact pol

private theorem table_ext {a b : ProofNetMol α} (hc : a.conclusions = b.conclusions)
    (hl : a.partner.length = b.partner.length)
    (hm : ∀ i, i < a.partner.length → a.mate i = b.mate i) : a = b := by
  have eq : a.partner = b.partner := by
    apply List.ext_getElem hl
    intro i hi hj
    simpa [mate, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj] using hm i hi
  cases a; cases b; simp_all

@[simp] theorem eta_size (f : MllFormula α) :
    (etaIdentity f).partner.length = f.leaves + f.leaves := by simp [etaIdentity]

theorem eta_head (f : MllFormula α) {i : Nat} (hi : i < f.leaves) :
    (etaIdentity f).mate i = f.leaves+i := by
  simp [mate, etaIdentity, List.getElem?_append_left, hi, Nat.add_comm]
theorem eta_tail (f : MllFormula α) {i : Nat} (hi : i < f.leaves) :
    (etaIdentity f).mate (f.leaves+i) = i := by
  simp [mate, etaIdentity, hi]

theorem eta_site (f : MllFormula α) : Site f [f.dual] (etaIdentity f) := by
  have hf : width (etaIdentity f).conclusions = f.leaves + f.leaves := by
    simp [etaIdentity, MllFormula.dual_leaves]
  have hl {i : Nat} (hi : i < f.leaves) :
      (etaIdentity f).lit (f.leaves+i) = ((etaIdentity f).lit i).map dualLit := by
    have hil : i < f.leafList.length := by simpa [MllFormula.leafList_length] using hi
    simp only [lit, etaIdentity, literals, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [List.getElem?_append_left hil, List.getElem?_append_right (by rw [MllFormula.leafList_length]; omega)]
    simp only [MllFormula.leafList_length, Nat.add_sub_cancel_left, MllFormula.leafList_dual,
      List.getElem?_map]
    rfl
  refine ⟨wf_of_edges (by rw [hf, eta_size]) ?_, rfl, fun i => by rw [eta_head f i.isLt]; omega⟩
  rw [hf]
  intro i hi
  by_cases h : i < f.leaves
  · rw [eta_head f h, eta_tail f h]; exact ⟨by omega,rfl,hl h⟩
  · let j := i-f.leaves
    have hj : j < f.leaves := by dsimp [j]; omega
    have e : i = f.leaves+j := by dsimp [j]; omega
    rw [e, eta_tail f hj, eta_head f hj, hl hj, dualLit_twice]
    exact ⟨by omega,rfl,rfl⟩

/-- Recover the selected, external-facing heads from a successful machine call. -/
theorem sites_of_splice [DecidableEq α] {f : MllFormula α} {a b p w : ProofNetMol α}
    (run : fig7SpliceHead f a b = some (p,w)) :
    ∃ g d, Site f g a ∧ Site f.dual d b := by
  unfold fig7SpliceHead at run
  split at run
  · rename_i x g y d hx hy
    split at run
    · rename_i guard
      obtain ⟨rfl,rfl,ha,hb,ex,ey⟩ := guard
      exact ⟨g,d,⟨ha,hx,ex⟩,⟨hb,hy,by simpa [MllFormula.dual_leaves] using ey⟩⟩
    · contradiction
  · contradiction

/-- If the executable `fig7SpliceHead` succeeds, the primary product has a
    well-formed signed matching and the second product is `etaIdentity ψ`.
    Well-formedness of the two inputs is the guard of the function itself.
    `WellFormed` is the matching condition only, not Danos–Regnier correctness. -/
theorem fig7SpliceHead_sound [DecidableEq α] {ψ : MllFormula α} {a b p w : ProofNetMol α}
    (run : fig7SpliceHead ψ a b = some (p,w)) :
    a.WellFormed ∧ b.WellFormed ∧ p.WellFormed ∧ w.WellFormed ∧ w = etaIdentity ψ := by
  obtain ⟨g,d,s,t⟩ := sites_of_splice run
  rw [s.fire t] at run
  cases run
  exact ⟨s.wf,t.wf,primary_wellFormed s t,(eta_site ψ).wf,rfl⟩

/-- Rotate the two consecutive blocks x,y. Coordinates in the old first block
    move after the second. Exchanging x and y gives the inverse renumbering. -/
def shift (x y i : Nat) := if i < x then y+i else i-x

theorem shift_lt {x y i : Nat} (hi : i < x+y) : shift x y i < y+x := by
  unfold shift; split <;> omega
theorem unshift {x y i : Nat} (hi : i < x+y) : shift y x (shift x y i) = i := by
  unfold shift; split <;> split <;> omega

def rotate (g d : Forest α) (a : ProofNetMol α) : ProofNetMol α :=
  ⟨d++g, tabulate (width d + width g) fun i =>
    shift (width g) (width d) (a.mate (shift (width d) (width g) i))⟩

theorem rotate_mate {g d : Forest α} {a : ProofNetMol α} {i : Nat}
    (hi : i < width g + width d) :
    (rotate g d a).mate (shift (width g) (width d) i) =
    shift (width g) (width d) (a.mate i) := by
  change (tabulate _ _).getD _ 0 = _
  rw [tabulate_read _ _ (shift_lt hi), unshift hi]

private theorem rotate_eta (f : MllFormula α) :
    rotate [f] [f.dual] (etaIdentity f) = etaIdentity f.dual := by
  apply table_ext (by simp [rotate, etaIdentity, MllFormula.dual_involutive])
    (by simp [rotate, MllFormula.dual_leaves])
  intro i hi
  simp only [rotate, tabulate_length, width_cons, width_nil, Nat.add_zero,
    MllFormula.dual_leaves] at hi
  change (tabulate _ _).getD i 0 = _
  rw [tabulate_read _ _ (by simpa [MllFormula.dual_leaves] using hi)]
  simp only [width_cons, width_nil, Nat.add_zero, MllFormula.dual_leaves]
  by_cases h : i < f.leaves
  · simp only [shift, h, ite_true, eta_tail f h, eta_head f.dual (by simpa [MllFormula.dual_leaves] using h),
      MllFormula.dual_leaves]
  · let j := i-f.leaves
    have hj : j < f.leaves := by dsimp [j]; omega
    have e : i = f.leaves+j := by dsimp [j]; omega
    have ht := eta_tail f.dual (i := j) (by simpa [MllFormula.dual_leaves] using hj)
    rw [MllFormula.dual_leaves] at ht
    rw [e, ht]
    simp [shift, show ¬ f.leaves+j < f.leaves by omega, eta_head f hj]

/-- Splicing the identity net on the left returns the other reactant unchanged. -/
theorem fig7_eta_left_noop [DecidableEq α] {f : MllFormula α} {d : Forest α}
    {b : ProofNetMol α} (t : Site f.dual d b) :
    fig7SpliceHead f (etaIdentity f) b = some (b, etaIdentity f) := by
  rw [(eta_site f).fire t]
  suffices eq : primary f.leaves [f.dual] d (etaIdentity f) b = b by rw [eq]
  have w : width [f.dual] = f.leaves := by simp [MllFormula.dual_leaves]
  have ex := t.exits
  have len := t.size
  rw [MllFormula.dual_leaves] at len ex
  apply table_ext (by simpa [primary] using t.head.symm) (by simp [primary,w,len])
  intro i hi
  by_cases h : i < f.leaves
  · rw [primary_left (by rwa [w]), w, eta_tail f h, ite_eq_left h]
    have := ex ⟨i,h⟩; change f.leaves ≤ b.mate i at this; omega
  · let j := i-f.leaves
    have e : i = f.leaves+j := by dsimp [j]; omega
    have hj : j < width d := by simp [primary,w] at hi; omega
    have hr := primary_right (n := f.leaves) (g := [f.dual]) (a := etaIdentity f) (b := b) hj
    rw [w, ← e] at hr
    rw [hr]; split
    · rename_i hk; rw [eta_head f hk]; omega
    · omega

/-- Splicing the identity net on the right returns the other reactant with its
    head formula moved to the end (`rotate`), not the identical table. -/
theorem fig7_eta_right_noop [DecidableEq α] {f : MllFormula α} {g : Forest α}
    {a : ProofNetMol α} (s : Site f g a) :
    fig7SpliceHead f a (etaIdentity f.dual) =
      some (rotate [f] g a, etaIdentity f) := by
  rw [s.fire (eta_site f.dual), MllFormula.dual_involutive]
  suffices eq : primary f.leaves g [f] a (etaIdentity f.dual) = rotate [f] g a by rw [eq]
  apply table_ext (a := primary f.leaves g [f] a (etaIdentity f.dual)) (b := rotate [f] g a) (by simp [primary, rotate]) (by simp [primary, rotate])
  intro i hi
  simp [primary] at hi
  change _ = (tabulate _ _).getD i 0
  rw [tabulate_read _ _ (by simpa using hi)]
  simp only [width_cons, width_nil, Nat.add_zero]
  by_cases h : i < width g
  · rw [primary_left h]
    simp only [shift, h, ite_true]
    split
    · rename_i hk
      rw [eta_head f.dual (by rwa [MllFormula.dual_leaves]), MllFormula.dual_leaves]; omega
    · rfl
  · let j := i-width g
    have e : i = width g+j := by dsimp [j]; omega
    have hj : j < f.leaves := by omega
    have ht := eta_tail f.dual (i := j) (by rwa [MllFormula.dual_leaves])
    rw [MllFormula.dual_leaves] at ht
    rw [e, primary_right (by simpa using hj), ht, ite_eq_left hj]
    have he := s.exits ⟨j,hj⟩
    change f.leaves ≤ a.mate j at he
    simp [shift, show ¬ width g+j < width g by omega, Nat.not_lt.mpr he]

/-- The conserved forest, including repeated occurrences and signs. -/
theorem splice_forest {f : MllFormula α} {g d : Forest α} {a b : ProofNetMol α}
    (s : Site f g a) (t : Site f.dual d b) :
    (a.conclusions ++ b.conclusions).Perm
      ((primary f.leaves g d a b).conclusions ++ (etaIdentity f).conclusions) := by
  rw [s.head, t.head]
  change (f :: (g ++ f.dual :: d)).Perm ((g++d) ++ [f,f.dual])
  apply (List.Perm.cons f (List.perm_middle (l₁ := g) (l₂ := d))).trans
  exact List.perm_append_comm (l₁ := [f, f.dual])

def axLinks (m : ProofNetMol α) := (literals m.conclusions).countP Prod.snd

/-- At two valid sites the splice succeeds with well-formed products, and the
    literal, link and gate counts of the products equal those of the reactants.
    The counts are functions of the conclusion lists alone, and the products'
    conclusions are by definition a rearrangement of the reactants'
    (`splice_forest`), so only well-formedness depends on the wiring.
    `axLinks` counts positive literals; `axLinks_exact` relates it to the table. -/
theorem fig7_conservation [DecidableEq α] {f : MllFormula α} {g d : Forest α} {a b : ProofNetMol α}
    (s : Site f g a) (t : Site f.dual d b) :
    ∃ p w, fig7SpliceHead f a b = some (p,w) ∧ w = etaIdentity f ∧
      p.WellFormed ∧ w.WellFormed ∧
      (literals a.conclusions ++ literals b.conclusions).Perm
        (literals p.conclusions ++ literals w.conclusions) ∧
      a.totalLeaves+b.totalLeaves = p.totalLeaves+w.totalLeaves ∧
      a.axLinks+b.axLinks = p.axLinks+w.axLinks ∧
      a.tensorGates+b.tensorGates = p.tensorGates+w.tensorGates ∧
      a.parGates+b.parGates = p.parGates+w.parGates := by
  have hf := splice_forest s t
  have hl := hf.flatMap_right MllFormula.leafList
  simp only [List.flatMap_append] at hl
  have sumEq {u v : List Nat} (h : u.Perm v) : u.sum = v.sum := by
    induction h <;> simp_all [Nat.add_left_comm]
  have count (F : MllFormula α → Nat) := sumEq (hf.map F)
  simp only [List.map_append, List.sum_append] at count
  exact ⟨_, _, s.fire t, rfl, primary_wellFormed s t, (eta_site f).wf, hl,
    count _, by simpa [axLinks,literals,List.countP_append] using hl.countP_eq Prod.snd,
    count _, count _⟩

/-- Reading every wire once in each direction permutes the finite address space. -/
theorem mate_permutation {a : ProofNetMol α} (wf : a.WellFormed) :
    ((List.range (width a.conclusions)).map a.mate).Perm (List.range (width a.conclusions)) := by
  have inv {i} (hi : i < width a.conclusions) : a.mate (a.mate i) = i := (wf.2 ⟨i,hi⟩).2.1
  have nd : ((List.range (width a.conclusions)).map a.mate).Nodup := by
    apply List.pairwise_map.mpr
    apply List.nodup_range.imp_of_mem
    intro i j hi hj ne eq
    exact ne ((inv (List.mem_range.mp hi)).symm.trans ((congrArg a.mate eq).trans (inv (List.mem_range.mp hj))))
  apply (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr
  intro k
  simp only [List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩; exact (wf.2 ⟨i,hi⟩).1
  · intro hk; exact ⟨a.mate k,(wf.2 ⟨k,hk⟩).1,inv hk⟩

/-- The additive positive-end statistic is exactly half the actual wire table. -/
theorem axLinks_exact {a : ProofNetMol α} (wf : a.WellFormed) : 2*a.axLinks = a.partner.length := by
  let n := width a.conclusions
  let xs := literals a.conclusions
  let sign := fun i => ((a.lit i).map Prod.snd).getD false
  have tab : (List.range n).map sign = xs.map Prod.snd := by
    apply List.ext_getElem (by simp [xs,n])
    intro i hi hj
    simp only [List.getElem_map,List.getElem_range]
    have h : i < xs.length := by simpa using hj
    simp [sign,lit,← show xs = literals a.conclusions from rfl,List.getElem?_eq_getElem h]
  have flip {i : Nat} (hi : i < n) : sign (a.mate i) = !sign i := by
    have hl := (wf.2 ⟨i,hi⟩).2.2.2
    change a.lit (a.mate i) = (a.lit i).map dualLit at hl
    have ib : i < xs.length := by simpa [xs,n] using hi
    change ((a.lit (a.mate i)).map Prod.snd).getD false = _
    rw [hl]
    simp [sign,lit,← show xs = literals a.conclusions from rfl,List.getElem?_eq_getElem ib,dualLit]
  have perm := (mate_permutation wf).map sign
  have eq : ((List.range n).map a.mate).map sign = ((List.range n).map sign).map (!·) := by
    rw [List.map_map,List.map_map]
    exact List.map_congr_left fun i hi => flip (List.mem_range.mp hi)
  change (((List.range n).map a.mate).map sign).Perm ((List.range n).map sign) at perm
  rw [eq,tab] at perm
  have counts := perm.countP_eq id
  simp only [List.countP_map,Function.id_comp] at counts
  have partition := List.length_eq_countP_add_countP Prod.snd (l := xs)
  have neg : xs.countP (fun z => !z.2) = xs.countP Prod.snd := counts
  change 2*xs.countP Prod.snd = a.partner.length
  rw [wf.1,← literals_length]
  change 2*xs.countP Prod.snd = xs.length
  have eqn : xs.length = xs.countP Prod.snd + xs.countP (fun z => !z.2) := by simpa using partition
  omega

/-- Discarding the detached cut trees gives the ordinary cut product on an
    external-head cut. Its losses are computed from the two input matchings. -/
theorem ruleA_primary_decay [DecidableEq α] {f : MllFormula α} {g d : Forest α}
    {a b : ProofNetMol α} (s : Site f g a) (t : Site f.dual d b) :
    ∃ p, fig7SpliceHead f a b = some (p,etaIdentity f) ∧
      a.conclusions.length+b.conclusions.length = p.conclusions.length+2 ∧
      a.axLinks+b.axLinks = p.axLinks+f.leaves ∧
      a.tensorGates+b.tensorGates = p.tensorGates+f.gates ∧
      a.parGates+b.parGates = p.parGates+f.gates ∧
      (a.axLinks+a.tensorGates+a.parGates) + (b.axLinks+b.tensorGates+b.parGates) =
        (p.axLinks+p.tensorGates+p.parGates) + (3*f.leaves-2) := by
  let p := primary f.leaves g d a b
  have ha := axLinks_exact s.wf
  have hb := axLinks_exact t.wf
  have hp := axLinks_exact (primary_wellFormed s t)
  rw [s.size] at ha
  rw [t.size,MllFormula.dual_leaves] at hb
  change 2*p.axLinks = (tabulate _ _).length at hp
  rw [tabulate_length] at hp
  have ax : a.axLinks+b.axLinks = p.axLinks+f.leaves := by omega
  have gates := f.tensor_add_par_eq_gates
  have ht : a.tensorGates+b.tensorGates = p.tensorGates+f.gates := by
    simp [tensorGates,s.head,t.head,p,primary,List.sum_append,MllFormula.dual_tensorCount]; omega
  have hr : a.parGates+b.parGates = p.parGates+f.gates := by
    simp [parGates,s.head,t.head,p,primary,List.sum_append,MllFormula.dual_parCount]; omega
  exact ⟨p,s.fire t,by simp [s.head,t.head,p,primary]; omega,ax,ht,hr,by have := f.gates_add_one; omega⟩

theorem rotate_inverse {g d : Forest α} {a : ProofNetMol α}
    (h : a.conclusions = g++d) (wf : a.WellFormed) :
    rotate d g (rotate g d a) = a := by
  have len := wf.1
  rw [h,width_append] at len
  apply table_ext (by simp [rotate,h]) (by simp [rotate,len])
  intro i hi
  simp [rotate] at hi
  have hb := (wf.2 ⟨i, by simpa [h] using hi⟩).1
  change a.mate i < width a.conclusions at hb
  rw [h,width_append] at hb
  have hr := rotate_mate (a := rotate g d a) (g := d) (d := g) (shift_lt hi)
  rw [unshift hi,rotate_mate hi,unshift hb] at hr
  exact hr

/-- Nonempty cyclic block exchange. Both tables are related by the inverse
    coordinate changes. The inverse equation follows for every valid input. -/
structure Rotation (a b : ProofNetMol α) : Prop where
  blocks : ∃ (x y : MllFormula α) (xs ys : Forest α),
    a.conclusions = (x::xs) ++ (y::ys) ∧ b = rotate (x::xs) (y::ys) a ∧
    a = rotate (y::ys) (x::xs) b

theorem Rotation.symm {a b : ProofNetMol α} (h : Rotation a b) : Rotation b a := by
  obtain ⟨⟨x,y,xs,ys,_,rfl,hr⟩⟩ := h
  exact ⟨⟨y,x,ys,xs,rfl,hr,rfl⟩⟩

private theorem eta_iff [DecidableEq α] {a : ProofNetMol α} :
    a.isEtaIdentity = true ↔ ∃ f, a = etaIdentity f := by
  constructor
  · intro h
    unfold isEtaIdentity at h
    split at h
    · rename_i f z _
      exact ⟨f, beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2⟩
    · contradiction
  · rintro ⟨f,rfl⟩; exact etaIdentity_isEta f

private theorem Rotation.eta [DecidableEq α] {a b : ProofNetMol α} (r : Rotation a b)
    (h : a.isEtaIdentity = true) : b.isEtaIdentity = true := by
  obtain ⟨f,rfl⟩ := eta_iff.mp h
  obtain ⟨⟨x,y,xs,ys,hc,rfl,_⟩⟩ := r
  change [f,f.dual] = x :: (xs ++ (y::ys)) at hc
  have len := congrArg List.length hc
  simp at len
  have hx : xs = [] := List.length_eq_zero_iff.mp (by omega)
  have hy : ys = [] := List.length_eq_zero_iff.mp (by omega)
  subst xs; subst ys
  simp only [List.nil_append, List.cons.injEq, and_true] at hc
  obtain ⟨rfl,rfl⟩ := hc
  rw [rotate_eta, etaIdentity_isEta]

/-- Vessel equality generated by permutation and cyclic exchange with wire renumbering. -/
inductive VesselEquiv : List (ProofNetMol α) → List (ProofNetMol α) → Prop where
  | perm {u v} : u.Perm v → VesselEquiv u v
  | rotate {a b} {rest : List (ProofNetMol α)} : Rotation a b → VesselEquiv (a::rest) (b::rest)
  | cons (a) {u v} : VesselEquiv u v → VesselEquiv (a::u) (a::v)
  | trans {u v w} : VesselEquiv u v → VesselEquiv v w → VesselEquiv u w

namespace VesselEquiv
theorem refl (v : List (ProofNetMol α)) : VesselEquiv v v := .perm (.refl _)
theorem symm {u v : List (ProofNetMol α)} (h : VesselEquiv u v) : VesselEquiv v u := by
  induction h with
  | perm h => exact .perm h.symm
  | rotate h => exact .rotate h.symm
  | cons a _ ih => exact .cons a ih
  | trans _ _ ih jh => exact jh.trans ih
end VesselEquiv

def countEta [DecidableEq α] (v : List (ProofNetMol α)) := v.countP isEtaIdentity

theorem VesselEquiv.statistics [DecidableEq α] {u v : List (ProofNetMol α)}
    (h : VesselEquiv u v) : u.length = v.length ∧ countEta u = countEta v := by
  induction h with
  | perm h => exact ⟨h.length_eq,h.countP_eq _⟩
  | rotate h =>
    have e := Bool.eq_iff_iff.mpr ⟨h.eta,h.symm.eta⟩
    exact ⟨rfl,by simp [countEta,List.countP_cons,e]⟩
  | cons a _ ih => simpa [countEta,List.countP_cons] using ih
  | trans _ _ ih jh => exact ⟨ih.1.trans jh.1,ih.2.trans jh.2⟩

private theorem contains_tail {f : MllFormula α} {g : Forest α} {a : ProofNetMol α}
    (s : Site f g a) : g ≠ [] := by
  rintro rfl
  have h0 : 0 < f.leaves := MllFormula.leaves_pos f
  have ub := (s.edge (i := 0) (by simp [h0])).1
  have lb := s.exits ⟨0,h0⟩
  simp at ub
  exact Nat.not_le_of_gt ub lb

theorem rotate_head_exchange {f : MllFormula α} {g : Forest α} {a : ProofNetMol α}
    (s : Site f g a) : Rotation a (rotate [f] g a) := by
  cases g with
  | nil => exact False.elim (contains_tail s rfl)
  | cons y ys => exact ⟨⟨f,y,[],ys,s.head,rfl,(rotate_inverse s.head s.wf).symm⟩⟩

/-- Ordered reaction channel, with concrete site witnesses on both sides of the cut. -/
structure Fig7Event [DecidableEq α] (u v : List (ProofNetMol α)) where
  f : MllFormula α
  g : Forest α
  d : Forest α
  a : ProofNetMol α
  b : ProofNetMol α
  p : ProofNetMol α
  w : ProofNetMol α
  rest : List (ProofNetMol α)
  left : Site f g a
  right : Site f.dual d b
  input : VesselEquiv u (a :: b :: rest)
  output : VesselEquiv (p :: w :: rest) v
  fire : fig7SpliceHead f a b = some (p,w)

def Fig7VesselStep [DecidableEq α] (u v : List (ProofNetMol α)) : Prop :=
  Nonempty (Fig7Event u v)

private theorem eta_at_head [DecidableEq α] {f : MllFormula α} {g : Forest α}
    {a : ProofNetMol α} (s : Site f g a) (h : a.isEtaIdentity = true) : a = etaIdentity f := by
  obtain ⟨t,rfl⟩ := eta_iff.mp h
  have hc := s.head
  change [t,t.dual] = f::g at hc
  cases hc
  rfl

theorem Fig7Event.nonwater [DecidableEq α] {u v : List (ProofNetMol α)}
    (e : Fig7Event u v) (changeState : ¬ VesselEquiv u v) :
    e.a.isEtaIdentity = false ∧ e.b.isEtaIdentity = false := by
  have same (h : VesselEquiv (e.a::e.b::e.rest) (e.p::e.w::e.rest)) :=
    changeState (e.input.trans (h.trans e.output))
  constructor <;> apply Bool.eq_false_iff.mpr
  · intro h
    have ha := eta_at_head e.left h
    have step := e.fire
    rw [ha, fig7_eta_left_noop e.right] at step
    obtain ⟨hp,hw⟩ := Prod.mk.inj (Option.some.inj step)
    apply same
    rw [ha,← hp,← hw]
    exact .perm (.swap ..)
  · intro h
    have hb := eta_at_head e.right h
    have step := e.fire
    rw [hb, fig7_eta_right_noop e.left] at step
    obtain ⟨hp, hw⟩ := Prod.mk.inj (Option.some.inj step)
    apply same
    rw [hb,← hp,← hw]
    apply (VesselEquiv.rotate (rotate_head_exchange e.left)).trans
    apply VesselEquiv.cons
    have rot := rotate_head_exchange (eta_site e.f)
    rw [rotate_eta] at rot
    exact .rotate rot.symm

theorem Fig7Event.length_eq [DecidableEq α] {u v : List (ProofNetMol α)}
    (e : Fig7Event u v) : v.length = u.length := by
  have := e.input.statistics.1
  have := e.output.statistics.1
  simp_all

theorem Fig7Event.water_gain [DecidableEq α] {u v : List (ProofNetMol α)}
    (e : Fig7Event u v) (hc : ¬ VesselEquiv u v) :
    countEta v = countEta u + 1 + (if e.p.isEtaIdentity then 1 else 0) := by
  obtain ⟨ha,hb⟩ := e.nonwater hc
  have step := e.fire
  rw [e.left.fire e.right] at step
  have hw := (Prod.mk.inj (Option.some.inj step)).2
  rw [e.input.statistics.2, ← e.output.statistics.2, ← hw]
  simp [countEta, List.countP_cons,ha,hb,etaIdentity_isEta]

theorem fig7_water_strict_inc [DecidableEq α] {u v : List (ProofNetMol α)}
    (hs : Fig7VesselStep u v) (hc : ¬ VesselEquiv u v) :
    v.length = u.length ∧ countEta u + 1 ≤ countEta v := by
  obtain ⟨e⟩ := hs
  exact ⟨e.length_eq,by rw [e.water_gain hc]; omega⟩

/-- Count only state-changing firings. Arbitrarily many identity collisions may intervene. -/
inductive Fig7Chain [DecidableEq α] : Nat → List (ProofNetMol α) → List (ProofNetMol α) → Prop where
  | nil (v) : Fig7Chain 0 v v
  | idle {k u v w} : Fig7VesselStep u v → VesselEquiv u v → Fig7Chain k v w → Fig7Chain k u w
  | fire {k u v w} : Fig7VesselStep u v → (¬ VesselEquiv u v) → Fig7Chain k v w → Fig7Chain (k+1) u w

/-- A chain has at most `length − countEta` state-changing firings, measured at
    its start. Each firing keeps the number of molecules (two in, two out) and,
    unless it is a no-op up to `VesselEquiv`, adds an identity net and consumes
    none. The second fact is `Fig7Event.nonwater`, from the two no-op theorems. -/
theorem fig7_water_lock_bound [DecidableEq α] {k : Nat} {u v : List (ProofNetMol α)}
    (h : Fig7Chain k u v) : k ≤ u.length - countEta u := by
  induction h with
  | nil => omega
  | idle _ he _ ih => rw [he.statistics.1,he.statistics.2]; exact ih
  | @fire k u v w hs hc _ ih =>
    have := fig7_water_strict_inc hs hc
    have ub {z : List (ProofNetMol α)} : countEta z ≤ z.length := List.countP_le_length
    have := ub (z := v)
    omega

/-- Every legal reordering of two adjacent blocks transports the signed matching. -/
theorem rotate_wellFormed {g d : Forest α} {a : ProofNetMol α}
    (hc : a.conclusions = g++d) (wf : a.WellFormed) : (rotate g d a).WellFormed := by
  let b := rotate g d a
  have lapp (u v : Forest α) : literals (u++v) = literals u ++ literals v := List.flatMap_append ..
  have pol {i : Nat} (hi : i < width g + width d) :
      b.lit (shift (width g) (width d) i) = a.lit i := by
    simp only [b,rotate,lit,hc,lapp]
    by_cases h : i < width g
    · simp [shift,h,List.getElem?_append_left]
    · have hj : i-width g < width d := by omega
      simp [shift,h,List.getElem?_append_left,List.getElem?_append_right,Nat.le_of_not_lt h,hj]
  apply wf_of_edges (by simp [rotate])
  intro j hj
  change j < width (d++g) at hj
  rw [width_append] at hj
  let i := shift (width d) (width g) j
  have hi := shift_lt hj
  have ij : shift (width g) (width d) i = j := unshift hj
  obtain ⟨hb,inv,_,hd⟩ := wf.2 ⟨i,by simpa [hc] using hi⟩
  change a.mate i < width a.conclusions at hb
  rw [hc,width_append] at hb
  change b.mate j < width (d++g) ∧ b.mate (b.mate j) = j ∧ b.lit (b.mate j) = (b.lit j).map dualLit
  rw [← ij,rotate_mate hi,rotate_mate hb,width_append,pol hb,pol hi]
  exact ⟨shift_lt hb,congrArg _ inv,hd⟩

/-- Select any conclusion as the next head. The selected suffix stays in order
    and its old prefix moves to the end, carrying all its incident wires. -/
theorem select_conclusion {a : ProofNetMol α} {pre post : Forest α} {f : MllFormula α}
    (hc : a.conclusions = pre ++ f::post) (wf : a.WellFormed) (rest : List (ProofNetMol α)) :
    let b := rotate pre (f::post) a
    b.conclusions = f :: (post++pre) ∧ b.WellFormed ∧ VesselEquiv (a::rest) (b::rest) := by
  refine ⟨rfl,rotate_wellFormed hc wf,?_⟩
  cases pre with
  | nil =>
    have equal : rotate [] (f::post) a = a := by
      apply table_ext (by simpa [rotate] using hc.symm) (by simp [rotate,wf.1,hc])
      intro i hi
      simp [rotate] at hi
      change (tabulate _ _).getD i 0 = _
      rw [tabulate_read _ _ (by simpa using hi)]
      simp [shift,hi]
    rw [equal]; exact .refl _
  | cons x xs =>
    exact .rotate ⟨⟨x,f,xs,post,hc,rfl,(rotate_inverse hc wf).symm⟩⟩

/-! ## Hydrolysis at a selected partition and ordered crossing wires -/

/-- Left endpoints of the cut wires in head-leaf order, relative to the left forest. -/
def tips (n : Nat) (a : ProofNetMol α) := tabulate n fun k => a.mate k - n

/-- Attach the tree f to a forest. Each listed tip is linked back to its head
    leaf. All other leaves retain their local partner, shifted past the head. -/
def reattach (f : MllFormula α) (g : Forest α) (ends : List Nat) (internal : Nat → Nat) :
    ProofNetMol α :=
  let n := f.leaves
  ⟨f::g, tabulate (n + width g) fun u =>
    if u < n then n + ends.getD u 0
    else
      let i := u-n
      let k := ends.idxOf i
      if k < n then k else n + internal i⟩

/-- Local indices of the opposite ends of the selected wires in the right forest. -/
private def farTips (p : ProofNetMol α) (g : Forest α) (ends : List Nat) :=
  ends.map fun i => p.mate i - width g

/-- The ordered tips cover exactly the crossing edges. Their signs and order
    specify how to attach the leaves of the chosen water species. -/
private def GeometricCut (f : MllFormula α) (g d : Forest α) (ends : List Nat)
    (p w : ProofNetMol α) : Prop :=
  p.WellFormed ∧ p.conclusions = g ++ d ∧ w = etaIdentity f ∧
  ends.length = f.leaves ∧ ends.Nodup ∧
  (∀ k : Fin ends.length, ends[k.val] < width g ∧ width g ≤ p.mate ends[k.val] ∧
    (literals g)[ends[k.val]]? = f.leafList[k.val]?.map dualLit) ∧
  (∀ i : Fin (width g), width g ≤ p.mate i → i.val ∈ ends)

private instance [DecidableEq α] (f : MllFormula α) (g d : Forest α) (ends : List Nat)
    (p w : ProofNetMol α) : Decidable (GeometricCut f g d ends p w) := by
  unfold GeometricCut
  infer_instance

/-- Split the primary at an ordered geometric cut and attach the two water heads. -/
def fig7Hydrolyze [DecidableEq α] (f : MllFormula α) (g d : Forest α)
    (ends : List Nat) (p w : ProofNetMol α) : Option (ProofNetMol α × ProofNetMol α) :=
  if GeometricCut f g d ends p w then
    some (reattach f g ends p.mate,
      reattach f.dual d (farTips p g ends) fun i => p.mate (width g+i) - width g)
  else none

private theorem tip_read {f : MllFormula α} {g : Forest α} {a : ProofNetMol α}
    (s : Site f g a) {k : Nat} (hk : k < f.leaves) :
    f.leaves + (tips f.leaves a).getD k 0 = a.mate k := by
  rw [tips,tabulate_read _ _ hk]
  have he := s.exits ⟨k,hk⟩
  change f.leaves ≤ a.mate k at he
  omega

private theorem reattach_inverse {f : MllFormula α} {g : Forest α} {a : ProofNetMol α}
    (s : Site f g a) (internal : Nat → Nat)
    (hkeep : ∀ i, i < width g → f.leaves ≤ a.mate (f.leaves+i) →
      internal i = a.mate (f.leaves+i) - f.leaves) :
    reattach f g (tips f.leaves a) internal = a := by
  apply table_ext (by simpa [reattach] using s.head.symm) (by simp [reattach,s.size])
  intro u hu
  simp [reattach] at hu
  change (tabulate _ _).getD u 0 = _
  rw [tabulate_read _ _ hu]
  by_cases hh : u < f.leaves
  · simpa only [hh, ↓reduceIte] using tip_read s hh
  · let i := u-f.leaves
    have eu : u = f.leaves+i := by dsimp [i]; omega
    have hi : i < width g := by omega
    let ends := tips f.leaves a
    let k := ends.idxOf i
    change (if u < f.leaves then _ else if k < f.leaves then k else f.leaves+internal i) = a.mate u
    rw [ite_eq_right hh]
    have len : ends.length = f.leaves := by simp [ends,tips]
    by_cases hk : k < f.leaves
    · have hind : ends.idxOf i < ends.length := by simpa only [len] using hk
      have hread : ends.getD k 0 = i := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < ends.length by omega),
          Option.getD_some]
        exact List.getElem_idxOf hind
      have he := tip_read s hk
      change f.leaves + ends.getD k 0 = a.mate k at he
      rw [hread, ← eu] at he
      have inv := (s.edge (i := k) (by omega)).2.1
      rw [← he] at inv
      simp [hk,inv]
    · have htail : f.leaves ≤ a.mate u := by
        apply Nat.le_of_not_gt
        intro hin
        have inv := (s.edge hu).2.1
        have hm : i ∈ ends := by
          change i ∈ (List.range f.leaves).map _
          exact List.mem_map.mpr ⟨a.mate u,List.mem_range.mpr hin,by dsimp [i]; rw [inv]⟩
        have hb := List.idxOf_lt_length_of_mem hm
        change k < ends.length at hb
        omega
      simp only [hk, ↓reduceIte]
      rw [eu] at htail ⊢
      rw [hkeep i hi htail]
      omega

section Reattachment
variable {f : MllFormula α} {g : Forest α} {ends : List Nat} {internal : Nat → Nat}

private theorem reattach_head {k : Nat} (hk : k < f.leaves) :
    (reattach f g ends internal).mate k = f.leaves + ends.getD k 0 := by
  change (tabulate _ _).getD _ 0 = _
  rw [tabulate_read _ _ (by omega : k < f.leaves + width g)]
  simp [hk]

private theorem reattach_tip (len : ends.length = f.leaves) (nd : ends.Nodup)
    {k : Nat} (hk : k < ends.length) (hi : ends[k] < width g) :
    (reattach f g ends internal).mate (f.leaves + ends[k]) = k := by
  change (tabulate _ _).getD _ 0 = _
  rw [tabulate_read _ _ (Nat.add_lt_add_left hi _)]
  simp [Nat.not_lt.mpr (Nat.le_add_right _ _), nd.idxOf_getElem k hk, show k < f.leaves by omega]

private theorem reattach_internal (len : ends.length = f.leaves)
    {i : Nat} (hi : i < width g) (hm : i ∉ ends) :
    (reattach f g ends internal).mate (f.leaves + i) = f.leaves + internal i := by
  change (tabulate _ _).getD _ 0 = _
  rw [tabulate_read _ _ (Nat.add_lt_add_left hi _)]
  simp [Nat.not_lt.mpr (Nat.le_add_right _ _), List.idxOf_eq_length hm, len]

private theorem tips_reattach (len : ends.length = f.leaves) :
    tips f.leaves (reattach f g ends internal) = ends := by
  apply List.ext_getElem (by simp [tips,len])
  intro k hk hk'
  have hkf : k < f.leaves := by omega
  simp [tips,tabulate,reattach_head hkf, List.getD_eq_getElem?_getD, hk']

/-- An uncut edge stays in this half with its involution and both literals
    intact. A cut edge becomes a pair consisting of its tip and a new head leaf. -/
private theorem reattach_site (len : ends.length = f.leaves) (nd : ends.Nodup)
    (tip : ∀ k : Fin ends.length, ends[k.val] < width g ∧
      (literals g)[ends[k.val]]? = f.leafList[k.val]?.map dualLit)
    (keep : ∀ i, i < width g → i ∉ ends → internal i < width g ∧ internal i ∉ ends ∧
      internal (internal i) = i ∧ (literals g)[internal i]? = (literals g)[i]?.map dualLit) :
    Site f g (reattach f g ends internal) := by
  let a := reattach f g ends internal
  have headLit {k : Nat} (hk : k < f.leaves) : a.lit k = f.leafList[k]? := by
    simp [a,reattach,lit,literals,List.getElem?_append_left,MllFormula.leafList_length,hk]
  have tailLit (i : Nat) : a.lit (f.leaves+i) = (literals g)[i]? := by
    simp [a,reattach,lit,literals,List.getElem?_append_right,MllFormula.leafList_length]
  have pair {k : Nat} (hk : k < ends.length) :
      a.mate k = f.leaves + ends[k] ∧ a.mate (f.leaves + ends[k]) = k ∧
      a.lit (f.leaves + ends[k]) = (a.lit k).map dualLit := by
    have h := tip ⟨k,hk⟩
    have hkf : k < f.leaves := by omega
    refine ⟨?_,reattach_tip len nd hk h.1,?_⟩
    · simp [a, reattach_head hkf, List.getD_eq_getElem?_getD, hk]
    · rw [tailLit,headLit hkf]; exact h.2
  refine ⟨wf_of_edges (by simp [reattach]) ?_, rfl, ?_⟩
  · intro u hu
    change u < f.leaves + width g at hu
    change a.mate u < f.leaves + width g ∧ a.mate (a.mate u) = u ∧
      a.lit (a.mate u) = (a.lit u).map dualLit
    by_cases hh : u < f.leaves
    · have hk : u < ends.length := by omega
      obtain ⟨h,inv,pol⟩ := pair hk
      rw [h]
      exact ⟨Nat.add_lt_add_left (tip ⟨u,hk⟩).1 _,inv,pol⟩
    · let i := u-f.leaves
      have eu : u = f.leaves + i := by dsimp [i]; omega
      have hi : i < width g := by omega
      rw [eu]
      by_cases hm : i ∈ ends
      · obtain ⟨k,hk,eq⟩ := List.getElem_of_mem hm
        rw [← eq]
        obtain ⟨h,inv,pol⟩ := pair hk
        rw [inv,pol,dualLit_twice]
        exact ⟨by omega,h,rfl⟩
      · obtain ⟨hb,hn,inv,pol⟩ := keep i hi hm
        rw [reattach_internal len hi hm,reattach_internal len hb hn, inv,tailLit,tailLit]
        exact ⟨by omega,rfl,pol⟩
  · intro k
    rw [reattach_head k.isLt]
    omega

end Reattachment

private theorem splice_of_geometricCut [DecidableEq α] {f : MllFormula α} {g d : Forest α}
    {ends : List Nat} {p w : ProofNetMol α} (cut : GeometricCut f g d ends p w) :
    let a := reattach f g ends p.mate
    let b := reattach f.dual d (farTips p g ends) fun i => p.mate (width g+i) - width g
    fig7SpliceHead f a b = some (p,w) := by
  obtain ⟨wf,hc,rfl,len,nd,tip,cover⟩ := cut
  let far := farTips p g ends
  let a := reattach f g ends p.mate
  let b := reattach f.dual d far fun i => p.mate (width g+i) - width g
  have farLen : far.length = ends.length := by simp [far,farTips]
  have dualLen : far.length = f.dual.leaves := by rw [farLen,len,MllFormula.dual_leaves]
  have edge {i : Nat} (hi : i < width g + width d) :
      p.mate i < width g + width d ∧ p.mate (p.mate i) = i ∧
      p.lit (p.mate i) = (p.lit i).map dualLit := by
    have h := wf.2 ⟨i,by simpa [hc] using hi⟩
    exact ⟨by simpa [hc] using h.1,h.2.1,h.2.2.2⟩
  have app : literals (g++d) = literals g ++ literals d := List.flatMap_append ..
  have leftLit {i : Nat} (hi : i < width g) : p.lit i = (literals g)[i]? := by
    simp [lit,hc,app,List.getElem?_append_left,hi]
  have rightLit (i : Nat) : p.lit (width g+i) = (literals d)[i]? := by
    simp [lit,hc,app,List.getElem?_append_right]
  have crossing (k : Nat) (hk : k < ends.length) :
      p.mate ends[k] = width g + far[k]'(by omega) ∧
      p.mate (width g + far[k]'(by omega)) = ends[k] ∧ far[k]'(by omega) < width d := by
    obtain ⟨bound,exitG,_⟩ := tip ⟨k,hk⟩
    change ends[k] < width g at bound
    have e := edge (i := ends[k]) (by omega)
    have eq : p.mate ends[k] = width g + far[k]'(by omega) := by
      simp only [far,farTips,List.getElem_map]
      change width g ≤ p.mate ends[k] at exitG
      omega
    exact ⟨eq,eq ▸ e.2.1,by omega⟩
  -- Involution recovers the left tip from the right, so the opposite ends are distinct.
  have farND : far.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt eq
    have ci := (crossing i (by omega)).2.1
    have cj := (crossing j (by omega)).2.1
    rw [eq] at ci
    exact (List.pairwise_iff_getElem.mp nd i j (by omega) (by omega) lt) (ci.symm.trans cj)
  have leftKeep {i : Nat} (hi : i < width g) (hn : i ∉ ends) : p.mate i < width g :=
    Nat.lt_of_not_ge fun h => hn (cover ⟨i,hi⟩ h)
  have rightKeep {i : Nat} (hi : i < width d) (hn : i ∉ far) : width g ≤ p.mate (width g+i) := by
    apply Nat.le_of_not_gt
    intro hl
    have inv := (edge (i := width g+i) (by omega)).2.1
    have hm := cover ⟨_,hl⟩ (by simpa only [Fin.val_mk,inv] using Nat.le_add_right (width g) i)
    obtain ⟨k,hk,eq⟩ := List.getElem_of_mem hm
    have c := (crossing k hk).1
    rw [eq,inv] at c
    have eqi : i = far[k] := Nat.add_left_cancel c
    exact hn (eqi ▸ List.getElem_mem (l := far) (n := k) (by omega))
  have s : Site f g a := by
    apply reattach_site len nd (fun k => ⟨(tip k).1,(tip k).2.2⟩)
    intro i hi hn
    have hj := leftKeep hi hn
    have e := edge (i := i) (by omega)
    refine ⟨hj,?_,e.2.1,?_⟩
    · intro hm
      obtain ⟨k,hk,eq⟩ := List.getElem_of_mem hm
      have h := (tip ⟨k,hk⟩).2.1
      change width g ≤ p.mate ends[k] at h
      rw [eq,e.2.1] at h
      omega
    · simpa only [leftLit hj,leftLit hi] using e.2.2
  have t : Site f.dual d b := by
    apply reattach_site dualLen farND
    · intro ⟨k,hk⟩
      have hk' : k < ends.length := by omega
      obtain ⟨eq,_,bound⟩ := crossing k hk'
      obtain ⟨hb,_,pol⟩ := tip ⟨k,hk'⟩
      change ends[k] < width g at hb
      have h := (edge (i := ends[k]) (by omega)).2.2
      rw [eq,rightLit,leftLit hb,pol,dualLit_twice] at h
      refine ⟨bound,?_⟩
      rw [MllFormula.leafList_dual,List.getElem?_map]
      change (literals d)[far[k]]? = (f.leafList[k]?.map dualLit).map dualLit
      rwa [dualLit_twice]
    · intro i hi hn
      have hj := rightKeep hi hn
      have e := edge (i := width g+i) (by omega)
      let j := p.mate (width g+i) - width g
      have eq : p.mate (width g+i) = width g+j := by dsimp [j]; omega
      rw [eq] at e
      refine ⟨by omega,?_,?_,?_⟩
      · intro hm
        obtain ⟨k,hk,hkEq⟩ := List.getElem_of_mem hm
        have c := (crossing k (by omega)).2.1
        change far[k] = j at hkEq
        rw [hkEq,e.2.1] at c
        have h := (tip ⟨k,by omega⟩).1
        change ends[k] < width g at h
        rw [← c] at h
        exact (Nat.not_lt.mpr (Nat.le_add_right _ _)) h
      · change p.mate (width g+j) - width g = i
        rw [e.2.1, Nat.add_sub_cancel_left]
      · simpa only [rightLit] using e.2.2
  -- Splicing rejoins each listed pair. On both complements it copies the old local edge.
  have back : primary f.leaves g d a b = p := by
    apply table_ext hc.symm (by simp [primary,wf.1,hc])
    intro u hu
    simp [primary] at hu
    have paired (k : Nat) (hk : k < ends.length) :
        (primary f.leaves g d a b).mate ends[k] = p.mate ends[k] ∧
        (primary f.leaves g d a b).mate (width g + far[k]'(by omega)) =
          p.mate (width g + far[k]'(by omega)) := by
      obtain ⟨eq,inv,bound⟩ := crossing k hk
      have left := (tip ⟨k,hk⟩).1
      have hkf : k < f.leaves := by omega
      have hkdual : k < f.dual.leaves := by simpa only [MllFormula.dual_leaves] using hkf
      have bt := reattach_tip (internal := fun i => p.mate (width g+i) - width g)
        dualLen farND (by omega : k < far.length) bound
      rw [MllFormula.dual_leaves] at bt
      have bh := reattach_head (g := d) (ends := far)
        (internal := fun i => p.mate (width g+i) - width g) hkdual
      rw [MllFormula.dual_leaves] at bh
      simp only [primary_left left,primary_right bound,a,b,reattach_tip len nd hk left,bt,
        hkf,↓reduceIte,bh,reattach_head hkf,Nat.add_sub_cancel_left,eq,inv,
        List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk,
        List.getElem?_eq_getElem (show k < far.length by omega),Option.getD_some,and_self]
    by_cases hl : u < width g
    · by_cases hm : u ∈ ends
      · obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hm
        exact (paired k hk).1
      · rw [primary_left hl,reattach_internal len hl hm]
        simp [Nat.not_lt.mpr (Nat.le_add_right _ _)]
    · let i := u - width g
      have eu : u = width g+i := by dsimp [i]; omega
      have hi : i < width d := by omega
      rw [eu]
      by_cases hm : i ∈ far
      · obtain ⟨k,hk,eq⟩ := List.getElem_of_mem hm
        rw [← eq]
        exact (paired k (by omega)).2
      · have h := reattach_internal (internal := fun i => p.mate (width g+i) - width g) dualLen hi hm
        rw [MllFormula.dual_leaves] at h
        rw [primary_right hi,h]
        simp [Nat.not_lt.mpr (Nat.le_add_right _ _)]
        have := rightKeep hi hm
        omega
  simpa only [back] using s.fire t

theorem fig7_hydrolysis_roundtrip [DecidableEq α] {f : MllFormula α} {g d : Forest α}
    {a b : ProofNetMol α} (s : Site f g a) (t : Site f.dual d b) :
    fig7Hydrolyze f g d (tips f.leaves a) (primary f.leaves g d a b) (etaIdentity f) =
      some (a,b) := by
  let n := f.leaves
  let p := primary n g d a b
  let ends := tips n a
  have len : ends.length = n := by simp [ends,tips]
  have read (k : Nat) (hk : k < ends.length) : n + ends[k] = a.mate k := by
    have h := tip_read s (k := k) (by omega)
    simpa [n,ends,List.getD_eq_getElem?_getD,show k < (tips n a).length from hk] using h
  have cross (k : Nat) (hk : k < ends.length) :
      ends[k] < width g ∧ p.mate ends[k] = width g + (b.mate k - n) ∧
      (literals g)[ends[k]]? = f.leafList[k]?.map dualLit := by
    have hkf : k < n := by omega
    have e := s.edge (i := k) (by omega)
    have eq := read k hk
    have bound : ends[k] < width g := by have h : a.mate k < n + width g := e.1; omega
    refine ⟨bound,?_,?_⟩
    · rw [primary_left bound,eq,e.2.1,ite_eq_left hkf]
    · rw [← s.tailLit,show f.leaves + ends[k] = a.mate k from eq,e.2.2.2,s.headLit hkf]
  have cut : GeometricCut f g d ends p (etaIdentity f) := by
    refine ⟨primary_wellFormed s t,rfl,rfl,len,?_,?_,?_⟩
    · apply List.pairwise_iff_getElem.mpr
      intro i j hi hj lt eq
      have ei := read i hi
      have ej := read j hj
      have invI := (s.edge (i := i) (by omega)).2.1
      have invJ := (s.edge (i := j) (by omega)).2.1
      rw [eq,ej] at ei
      rw [ei,invI] at invJ
      omega
    · intro ⟨k,hk⟩
      obtain ⟨bound,eq,pol⟩ := cross k hk
      exact ⟨bound,eq ▸ Nat.le_add_right _ _,pol⟩
    · intro ⟨i,hi⟩ exitG
      change width g ≤ p.mate i at exitG
      rw [primary_left hi] at exitG
      split at exitG
      · rename_i hk
        have e := (s.edge (i := n+i) (by omega)).2.1
        apply List.mem_map.mpr
        exact ⟨_,List.mem_range.mpr hk,by simp [e]⟩
      · have h := (s.edge (i := n+i) (by omega)).1
        change a.mate (n+i) < n + width g at h
        omega
  have far : farTips p g ends = tips f.dual.leaves b := by
    rw [MllFormula.dual_leaves]
    apply List.ext_getElem (by simp [farTips,tips,len,n])
    intro k hk _
    have hk' : k < ends.length := by simpa [farTips] using hk
    simp only [farTips,List.getElem_map,(cross k hk').2.1,Nat.add_sub_cancel_left,
      tips,tabulate,List.getElem_range,n]
  have ha : reattach f g ends p.mate = a := by
    apply reattach_inverse s
    intro i hi h
    rw [primary_left hi,ite_eq_right (Nat.not_lt.mpr h)]
  have hb : reattach f.dual d (tips f.dual.leaves b) (fun i => p.mate (width g+i)-width g) = b := by
    apply reattach_inverse t
    intro i hi h
    rw [MllFormula.dual_leaves] at h ⊢
    rw [primary_right hi,ite_eq_right (Nat.not_lt.mpr h)]
    dsimp [n]; omega
  change fig7Hydrolyze f g d ends p _ = _
  rw [fig7Hydrolyze,ite_eq_left cut,far,ha,hb]

/-- For fixed products and water species, the reactants recover the split and
    the ordered tips. Conversely, those cut data reconstruct the reactants. -/
theorem fig7Hydrolyze_iff_splice [DecidableEq α]
    {f : MllFormula α} {g d : Forest α} {ends : List Nat} {p w a b : ProofNetMol α} :
    fig7Hydrolyze f g d ends p w = some (a,b) ↔
    fig7SpliceHead f a b = some (p,w) ∧
      a.conclusions = f :: g ∧ b.conclusions = f.dual :: d ∧ ends = tips f.leaves a := by
  constructor
  · intro run
    unfold fig7Hydrolyze at run
    split at run
    · rename_i cut
      cases run
      exact ⟨splice_of_geometricCut cut,rfl,rfl,(tips_reattach cut.2.2.2.1).symm⟩
    · contradiction
  · rintro ⟨run,ha,hb,rfl⟩
    obtain ⟨g',d',s,t⟩ := sites_of_splice run
    cases (List.cons.inj (ha.symm.trans s.head)).2
    cases (List.cons.inj (hb.symm.trans t.head)).2
    rw [s.fire t] at run
    cases run
    exact fig7_hydrolysis_roundtrip s t

theorem hydrolysis_sound [DecidableEq α] {f : MllFormula α} {g d : Forest α} {ends : List Nat}
    {p w a b : ProofNetMol α} (h : fig7Hydrolyze f g d ends p w = some (a,b)) :
    a.WellFormed ∧ b.WellFormed ∧ fig7SpliceHead f a b = some (p,w) := by
  have run := (fig7Hydrolyze_iff_splice.mp h).1
  have wf := fig7SpliceHead_sound run
  exact ⟨wf.1,wf.2.1,run⟩

/-- A hydrolysis channel records a partition and its ordered cuts in the
    product vessel. Its reaction witness is a successful reverse execution. -/
structure HydroEvent [DecidableEq α] (v u : List (ProofNetMol α)) where
  f : MllFormula α
  g : Forest α
  d : Forest α
  ends : List Nat
  p : ProofNetMol α
  w : ProofNetMol α
  a : ProofNetMol α
  b : ProofNetMol α
  rest : List (ProofNetMol α)
  input : VesselEquiv v (p :: w :: rest)
  output : VesselEquiv (a :: b :: rest) u
  fire : fig7Hydrolyze f g d ends p w = some (a,b)

section ChannelBijection
variable [DecidableEq α] {u v : List (ProofNetMol α)}

def Fig7Event.toHydro (e : Fig7Event u v) : HydroEvent v u where
  f := e.f
  g := e.g
  d := e.d
  ends := tips e.f.leaves e.a
  p := e.p
  w := e.w
  a := e.a
  b := e.b
  rest := e.rest
  input := e.output.symm
  output := e.input.symm
  fire := fig7Hydrolyze_iff_splice.mpr ⟨e.fire,e.left.head,e.right.head,rfl⟩

private theorem HydroEvent.sites (h : HydroEvent v u) : Site h.f h.g h.a ∧ Site h.f.dual h.d h.b := by
  obtain ⟨run,ha,hb,_⟩ := fig7Hydrolyze_iff_splice.mp h.fire
  obtain ⟨g,d,s,t⟩ := sites_of_splice run
  rw [(List.cons.inj (ha.symm.trans s.head)).2,(List.cons.inj (hb.symm.trans t.head)).2]
  exact ⟨s,t⟩

def HydroEvent.toFig7 (h : HydroEvent v u) : Fig7Event u v where
  f := h.f
  g := h.g
  d := h.d
  a := h.a
  b := h.b
  p := h.p
  w := h.w
  rest := h.rest
  left := h.sites.1
  right := h.sites.2
  input := h.output.symm
  output := h.input.symm
  fire := (fig7Hydrolyze_iff_splice.mp h.fire).1

@[simp] theorem Fig7Event.toHydro_toFig7 (e : Fig7Event u v) : e.toHydro.toFig7 = e := rfl

@[simp] theorem HydroEvent.toFig7_toHydro (h : HydroEvent v u) : h.toFig7.toHydro = h := by
  obtain ⟨_,_,_,ends,_,_,_,_,_,_,_,run⟩ := h
  obtain ⟨_,_,_,rfl⟩ := fig7Hydrolyze_iff_splice.mp run
  rfl

end ChannelBijection

/-- Independently executable reverse channel for the very same selected collision. -/
theorem Fig7Event.reverse [DecidableEq α] {u v : List (ProofNetMol α)}
    (e : Fig7Event u v) :
    fig7Hydrolyze e.f e.g e.d (tips e.f.leaves e.a) e.p e.w = some (e.a,e.b) ∧
    VesselEquiv v (e.p::e.w::e.rest) ∧ VesselEquiv (e.a::e.b::e.rest) u :=
  ⟨e.toHydro.fire,e.output.symm,e.input.symm⟩

/-- Exact converse at the graph level. Quantifying over the split and the
    ordered crossing wires forgets precisely the site choice needed by hydrolysis. -/
theorem ester_iff_hydrolysis [DecidableEq α] {f : MllFormula α} {a b p w : ProofNetMol α} :
    fig7SpliceHead f a b = some (p,w) ↔
    ∃ g d ends, fig7Hydrolyze f g d ends p w = some (a,b) := by
  constructor
  · intro run
    obtain ⟨g,d,s,t⟩ := sites_of_splice run
    rw [s.fire t] at run
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj run)
    exact ⟨_,_,_,fig7_hydrolysis_roundtrip s t⟩
  · rintro ⟨_,_,_,run⟩; exact (fig7Hydrolyze_iff_splice.mp run).1

/-! ## Integer equilibrium weights on selected reversible reaction channels -/

/-- A weight depending only on the number of identity nets `η` and the number
    of molecules `L`: `p^η · q^(L−η)`. -/
def gibbsWeight [DecidableEq α] (p q : Nat) (v : List (ProofNetMol α)) :=
  p ^ countEta v * q ^ (v.length - countEta v)

private theorem balance_of_gain [DecidableEq α] {u v : List (ProofNetMol α)}
    {j : Nat} (p q : Nat) (len : v.length = u.length) (gain : countEta v = countEta u+j) :
    gibbsWeight p q u * p^j = gibbsWeight p q v * q^j := by
  have h : countEta v ≤ v.length := List.countP_le_length
  have split : u.length-countEta u = (v.length-countEta v)+j := by omega
  unfold gibbsWeight
  rw [split, Nat.pow_add, gain, Nat.pow_add]
  ac_rfl

theorem Fig7Event.nondecreasing [DecidableEq α] {u v : List (ProofNetMol α)} (e : Fig7Event u v) :
    countEta u ≤ countEta v := by
  by_cases h : VesselEquiv u v
  · exact Nat.le_of_eq h.statistics.2
  · have := e.water_gain h; omega

/-- Rates are assigned here by definition: a forward event that gains j identity
    nets gets `p^j`, its reverse gets `q^j`. Usually j=1. Two noncanonical
    matchings can also cancel to water, producing j=2 and rates p² and q².
    Exchanges and identity collisions have j=0 and unit rates in both directions. -/
inductive ReversibleFig7 [DecidableEq α] (p q : Nat) :
    List (ProofNetMol α) → List (ProofNetMol α) → Nat → Nat → Prop where
  | ester {u v} (_e : Fig7Event u v) :
    ReversibleFig7 p q u v (p^(countEta v-countEta u)) (q^(countEta v-countEta u))
  | hydro {u v} (_h : HydroEvent v u) :
    ReversibleFig7 p q v u (q^(countEta v-countEta u)) (p^(countEta v-countEta u))

theorem ReversibleFig7.reverse [DecidableEq α] {p q r s : Nat} {u v : List (ProofNetMol α)}
    (h : ReversibleFig7 p q u v r s) : ReversibleFig7 p q v u s r := by
  cases h with
  | ester e => exact .hydro e.toHydro
  | hydro h => exact .ester h.toFig7

/-- `W(u)·p^j = W(v)·q^j` for the rates and weight defined above. Given the
    definitions this is the identity `p^η q^(L−η) p^j = p^(η+j) q^(L−η−j) q^j`.
    The inputs from the splice are that `L` is unchanged and `η` never
    decreases along a forward event. -/
theorem ReversibleFig7.balance [DecidableEq α] {p q r s : Nat} {u v : List (ProofNetMol α)}
    (h : ReversibleFig7 p q u v r s) : gibbsWeight p q u * r = gibbsWeight p q v * s := by
  cases h with
  | ester e =>
    have := e.nondecreasing
    exact balance_of_gain p q e.length_eq (by omega)
  | hydro h =>
    have := h.toFig7.nondecreasing
    exact (balance_of_gain p q h.toFig7.length_eq (by omega)).symm

/-- Both orientations carry their own reaction data, so a finite list can
    count parallel channels between the same pair of vessels with multiplicity. -/
inductive Fig7Channel [DecidableEq α] (u v : List (ProofNetMol α)) where
  | ester : Fig7Event u v → Fig7Channel u v
  | hydro : HydroEvent u v → Fig7Channel u v

section Aggregate
variable [DecidableEq α] {u v : List (ProofNetMol α)}

def Fig7Channel.reverse : Fig7Channel u v → Fig7Channel v u
  | .ester e => .hydro e.toHydro
  | .hydro h => .ester h.toFig7

@[simp] theorem Fig7Channel.reverse_reverse (c : Fig7Channel u v) : c.reverse.reverse = c := by
  cases c <;> simp [Fig7Channel.reverse]

def Fig7Channel.rate (p q : Nat) : Fig7Channel u v → Nat
  | .ester _ => p^(countEta v - countEta u)
  | .hydro _ => q^(countEta u - countEta v)

private theorem Fig7Channel.balance (p q : Nat) (c : Fig7Channel u v) :
    gibbsWeight p q u * c.rate p q = gibbsWeight p q v * c.reverse.rate p q := by
  cases c with
  | ester e => exact (ReversibleFig7.ester e).balance
  | hydro h => exact (ReversibleFig7.hydro h).balance

def aggRate (p q : Nat) (channels : List (Fig7Channel u v)) : Nat :=
  (channels.map (Fig7Channel.rate p q)).sum

/-- Sum of `ReversibleFig7.balance` over a list of channels and the list of
    their reverses, which the caller supplies as `paired`. The rates are the
    ones defined to be `p^j` and `q^j`. No Markov chain, stationary
    distribution or simulated reactor appears in this file. -/
theorem aggregate_detailed_balance (p q : Nat) (uv : List (Fig7Channel u v))
    (vu : List (Fig7Channel v u)) (paired : (uv.map Fig7Channel.reverse).Perm vu) :
    gibbsWeight p q u * aggRate p q uv = gibbsWeight p q v * aggRate p q vu := by
  have perm := (paired.map (Fig7Channel.rate p q)).sum_nat
  change aggRate p q (uv.map Fig7Channel.reverse) = aggRate p q vu at perm
  rw [← perm]
  clear perm paired
  induction uv with
  | nil => simp [aggRate]
  | cons c cs ih =>
    simp only [List.map_cons,aggRate,List.sum_cons,Nat.mul_add] at ih ⊢
    rw [c.balance,ih]

end Aggregate

theorem exact_pairwise_detailed_balance [DecidableEq α] {u v : List (ProofNetMol α)}
    (p q : Nat) (e : Fig7Event u v) (gain : countEta v = countEta u + 1) :
    ReversibleFig7 p q u v p q ∧ ReversibleFig7 p q v u q p ∧
      gibbsWeight p q u * p = gibbsWeight p q v * q := by
  have j : countEta v-countEta u = 1 := by omega
  have h := ReversibleFig7.ester (p := p) (q := q) e
  rw [j,Nat.pow_one,Nat.pow_one] at h
  exact ⟨h,h.reverse,h.balance⟩

inductive ReversiblePath [DecidableEq α] (p q : Nat) :
    List (ProofNetMol α) → List (ProofNetMol α) → Nat → Nat → Prop where
  | nil (v) : ReversiblePath p q v v 1 1
  | cons {u v w r s rf sr} : ReversibleFig7 p q u v r s → ReversiblePath p q v w rf sr →
    ReversiblePath p q u w (r*rf) (s*sr)

theorem ReversiblePath.balance [DecidableEq α] {u v : List (ProofNetMol α)} {p q r s : Nat}
    (h : ReversiblePath p q u v r s) : gibbsWeight p q u*r = gibbsWeight p q v*s := by
  induction h with
  | nil => rfl
  | @cons u v w r s rf sr edge _ ih =>
    calc
      _ = (gibbsWeight p q u * r)*rf := by ac_rfl
      _ = (gibbsWeight p q v * rf)*s := by rw [edge.balance]; ac_rfl
      _ = _ := by rw [ih]; ac_rfl

/-- Along a path that returns to an equivalent vessel, the product of forward
    rates equals the product of reverse rates. This holds for any rates that
    satisfy pairwise balance against a positive function of the state, here
    by `ReversiblePath.balance` and cancellation. -/
theorem closed_cycle_rates [DecidableEq α] {u v : List (ProofNetMol α)} {p q r s : Nat}
    (hp : 0 < p) (hq : 0 < q) (h : ReversiblePath p q u v r s) (closed : VesselEquiv u v) :
    r = s := by
  have eq := h.balance
  have same : gibbsWeight p q u = gibbsWeight p q v := by
    simp [gibbsWeight,closed.statistics.1,closed.statistics.2]
  rw [← same] at eq
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.pow_pos hp) (Nat.pow_pos hq)) eq

/-- One evaluated example. Two identical atoms make a transposed matching
    possible on each reactant, and both transpositions cancel in the primary,
    so one collision gains two identity nets. -/
theorem two_water_example :
    let f : MllFormula Unit := .tensor (.pos ()) (.pos ())
    let a : ProofNetMol Unit := ⟨[f,f.dual],[3,2,1,0]⟩
    let b : ProofNetMol Unit := ⟨[f.dual,f],[3,2,1,0]⟩
    a.WellFormed ∧ b.WellFormed ∧ a.isEtaIdentity = false ∧ b.isEtaIdentity = false ∧
    fig7SpliceHead f a b = some (etaIdentity f.dual,etaIdentity f) ∧
    fig7Hydrolyze f [f.dual] [f] [1,0] (etaIdentity f.dual) (etaIdentity f) = some (a,b) := by
  decide

/-- Either orientation of the transposed two-leaf matching is a valid site
    as soon as the alphabet contains one atom. -/
private theorem transposed_sites (x : α) :
    let f : MllFormula α := .tensor (.pos x) (.pos x)
    let a : ProofNetMol α := ⟨[f,f.dual],[3,2,1,0]⟩
    let b : ProofNetMol α := ⟨[f.dual,f],[3,2,1,0]⟩
    Site f [f.dual] a ∧ Site f.dual [f] b := by
  dsimp only
  constructor <;> refine ⟨⟨rfl,?_⟩,rfl,?_⟩
  case left.refine_1 | right.refine_1 =>
    rintro ⟨_ | _ | _ | _ | i,hi⟩
    all_goals first
      | exact ⟨of_decide_eq_true rfl,rfl,of_decide_eq_true rfl,rfl⟩
      | change i+4 < 4 at hi; omega
  case left.refine_2 | right.refine_2 =>
    rintro ⟨_ | _ | i,hi⟩
    all_goals first
      | exact of_decide_eq_true rfl
      | change i+2 < 2 at hi; omega

/-- The gain-two collision exists over any inhabited atom alphabet. Its
    detailed-balance equation with constant rates would force p = q. -/
theorem no_constant_rates_for_changed_events [DecidableEq α] (x : α)
    {p q : Nat} (hp : 0 < p) (hq : 0 < q) (hne : p ≠ q) :
    ¬ (∀ {u v : List (ProofNetMol α)}, Fig7Event u v → (¬ VesselEquiv u v) →
      gibbsWeight p q u * p = gibbsWeight p q v * q) := by
  let f : MllFormula α := .tensor (.pos x) (.pos x)
  let a : ProofNetMol α := ⟨[f,f.dual],[3,2,1,0]⟩
  let b : ProofNetMol α := ⟨[f.dual,f],[3,2,1,0]⟩
  let u := [a,b]
  let v := [etaIdentity f.dual,etaIdentity f]
  obtain ⟨s,t⟩ := transposed_sites x
  let e : Fig7Event u v := ⟨f,[f.dual],[f],a,b,_,_,[],s,t,.refl _,.refl _,s.fire t⟩
  have nonwater {ψ : MllFormula α} {g : Forest α} {m : ProofNetMol α} (site : Site ψ g m)
      (different : m.mate 0 ≠ (etaIdentity ψ).mate 0) : m.isEtaIdentity = false :=
    Bool.eq_false_iff.mpr fun hw => different (congrArg (fun z => z.mate 0) (eta_at_head site hw))
  have ha : a.isEtaIdentity = false := nonwater s (of_decide_eq_true rfl)
  have hb : b.isEtaIdentity = false := nonwater t (of_decide_eq_true rfl)
  have cu : countEta u = 0 := by simp [u,countEta,ha,hb]
  have cv : countEta v = 2 := by simp [v,countEta,etaIdentity_isEta]
  intro balance
  have eq := balance e (fun equiv => by have := equiv.statistics.2; omega)
  simp [gibbsWeight,cu,cv,show u.length = 2 from rfl,show v.length = 2 from rfl,Nat.pow_succ] at eq
  apply hne
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hp hq)
  calc
    p * (p*q) = (p*p)*q := by ac_rfl
    _ = (q*q)*p := eq.symm
    _ = q*(p*q) := by ac_rfl

/-- The published Figure 7 is a one-water channel in both executable directions. -/
theorem fig7_hydrolysis_exact :
    let ends := [0,1,2]
    fig7Hydrolyze fig7_beta [fig7_alpha,fig7_gamma] [fig7_delta] ends
      fig7_product1 (etaIdentity fig7_beta) = some (fig7_reactant1,fig7_reactant2) ∧
    countEta [fig7_reactant1,fig7_reactant2] = 0 ∧
    countEta [fig7_product1,etaIdentity fig7_beta] = 1 := by decide

/-- One listed crossing has the right sign, but the second wire also crosses
    this split and would have no endpoint in either reattached head. -/
theorem hydrolysis_rejects_incomplete_cut :
    let f : MllFormula Unit := .neg ()
    let g := [f.dual,f.dual]
    let d := [f,f]
    let p : ProofNetMol Unit := ⟨g ++ d,[2,3,0,1]⟩
    p.WellFormed ∧ fig7Hydrolyze f g d [0] p (etaIdentity f) = none := by decide

end ProofNetMol

/-! ## 4. Theorem 3: Finite-Bath Interaction Combinators & Template Duplication -/

/-- Cell-count 4-vector `(γ₀, γ₁, δ, ε)` for a net, molecule, or monomer bath. -/
structure CellVec where
  con0 : Nat
  con1 : Nat
  dup  : Nat
  era  : Nat
  deriving DecidableEq, Repr

namespace CellVec

def add (u v : CellVec) : CellVec :=
  ⟨u.con0 + v.con0, u.con1 + v.con1, u.dup + v.dup, u.era + v.era⟩

instance : Add CellVec := ⟨add⟩

@[simp] theorem add_def (u v : CellVec) : u + v = add u v := rfl

theorem add_assoc (a b c : CellVec) : a + b + c = a + (b + c) := by
  cases a; cases b; cases c; simp [add_def, add, Nat.add_assoc]

theorem add_comm (a b : CellVec) : a + b = b + a := by
  cases a; cases b; simp [add_def, add, Nat.add_comm]

def zero : CellVec := ⟨0, 0, 0, 0⟩

theorem add_zero (a : CellVec) : a + zero = a := by
  cases a; simp [add_def, add, zero]

end CellVec

/-- Linear arithmetic: subtracting the principal-port count
    `n_γ0 + n_γ1 + n_δ + n_ε = w_pa + f_prin` from the auxiliary-port count
    `2*(n_γ0 + n_γ1 + n_δ) = w_pa + 2*w_aa + f_aux` gives
    `n_γ0 + n_γ1 + n_δ - n_ε = 2*w_aa + f_aux - f_prin`. Both counts are
    hypotheses about seven numbers. No net is constructed, so it is not shown
    here that a reduced net satisfies them. -/
theorem port_cell_identity
    (c : CellVec) (w_pa w_aa f_prin f_aux : Nat)
    (h_prin : c.con0 + c.con1 + c.dup + c.era = w_pa + f_prin)
    (h_aux  : 2 * (c.con0 + c.con1 + c.dup) = w_pa + 2 * w_aa + f_aux) :
    (c.con0 + c.con1 + c.dup : Int) - (c.era : Int) =
      2 * (w_aa : Int) + (f_aux : Int) - (f_prin : Int) := by
  omega

/-- State of a conserved-bath interaction-combinator reactor. -/
structure ReactorState where
  flask   : List CellVec
  scratch : CellVec
  bath    : CellVec
  deriving DecidableEq, Repr

namespace ReactorState

def flaskCells (xs : List CellVec) : CellVec :=
  xs.foldr (· + ·) CellVec.zero

/-- Total conserved 4-component cell mass `M = flask + scratch + bath`. -/
def totalMass (s : ReactorState) : CellVec :=
  flaskCells s.flask + s.scratch + s.bath

/-- The 3-cell duplicator enzyme `Δ = λx. (x ⊗ x)` (`1 γ₀, 1 γ₁, 1 δ, 0 ε`). -/
def deltaDuplicator : CellVec := ⟨1, 1, 1, 0⟩

/-- Arithmetic on cell-count vectors for `Δ + M → M + M`. For a `δ`-free
    `M = ⟨a₀, a₁, 0, e⟩` whose counts satisfy the two port equations with
    `f_prin = 1, f_aux = 0`, we get `2 * w_aa + e = a₀ + a₁ + 1`, and the state
    `{M, M}` with bath `⟨b₀ + 1 - a₀, b₁ + 1 - a₁, bd + 1, be - e⟩` has the same
    total as `{Δ, M}` with bath `⟨b₀, b₁, bd, be⟩`. The final state is written
    into the statement. No reduction is run, so this does not show that the
    duplication happens or that it ends in that bath. -/
theorem template_duplication_stoichiometry
    (a₀ a₁ e w_pa w_aa : Nat)
    (h_prin : a₀ + a₁ + 0 + e = w_pa + 1)
    (h_aux  : 2 * (a₀ + a₁ + 0) = w_pa + 2 * w_aa + 0)
    (b₀ b₁ bd be : Nat)
    (hb₀ : a₀ ≤ b₀ + 1)
    (hb₁ : a₁ ≤ b₁)
    (hbe : e ≤ be) :
    let M : CellVec := ⟨a₀, a₁, 0, e⟩
    let rest : List CellVec := []
    let sInit : ReactorState := ⟨deltaDuplicator :: M :: rest, CellVec.zero, ⟨b₀, b₁, bd, be⟩⟩
    let sFinal : ReactorState :=
      ⟨M :: M :: rest, CellVec.zero, ⟨b₀ + 1 - a₀, b₁ + 1 - a₁, bd + 1, be - e⟩⟩
    2 * w_aa + e = a₀ + a₁ + 1 ∧ sFinal.totalMass = sInit.totalMass := by
  refine ⟨by omega, ?_⟩
  simp only [totalMass, flaskCells, deltaDuplicator, List.foldr_cons, List.foldr_nil,
    CellVec.add_def, CellVec.add, CellVec.zero, CellVec.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

end ReactorState

/-! ## Finite port arena and finite-bath interaction rules -/

inductive BinKind where
  | con0 | con1 | dup
  deriving DecidableEq, Repr

inductive CombKind where
  | bin (kind : BinKind) | era
  deriving DecidableEq, Repr

abbrev PortId := Nat × Fin 3
abbrev WireTable := List (PortId × PortId)
abbrev Slot := Nat × Option CombKind

namespace WireTable

def mark (p q : PortId) : Nat := if p = q then 1 else 0

/-- Number of ends at this port, counting a self-loop twice. -/
def ends (p : PortId) : WireTable → Nat
  | [] => 0
  | (x,y)::ws => mark p x + mark p y + ends p ws

/-- The involution lookup. An unused address reads back as itself. -/
def wire : WireTable → PortId → PortId
  | [], p => p
  | (x,y)::ws, p => if p=x then y else if p=y then x else wire ws p

theorem reciprocal {ws : WireTable} (unique : ∀ p, ends p ws ≤ 1) {p : PortId}
    (hp : ends p ws = 1) :
    ends (wire ws p) ws = 1 ∧ wire ws (wire ws p) = p ∧ wire ws p ≠ p := by
  induction ws generalizing p with
  | nil => simp [ends] at hp
  | cons e ws ih =>
    obtain ⟨x,y⟩ := e
    have ux := unique x
    have uy := unique y
    have hxy : x ≠ y := by rintro rfl; simp [ends,mark] at ux; omega
    by_cases hx : p=x
    · subst p
      have hy : ends y ws = 0 := by simp [ends,mark,Ne.symm hxy] at uy; omega
      simp [ends,wire,mark,Ne.symm hxy,hy]
    by_cases hy : p=y
    · subst p
      have hz : ends x ws = 0 := by simp [ends,mark,hxy] at ux; omega
      simp [ends,wire,mark,hxy,Ne.symm hxy,hz]
    have hp' : ends p ws = 1 := by simpa [ends,mark,hx,hy] using hp
    obtain ⟨hq,inv,ne⟩ := ih (fun z => by have := unique z; simp only [ends] at this; omega) hp'
    have qx : wire ws p ≠ x := by intro eq; rw [eq] at hq; simp [ends,mark,hq] at ux
    have qy : wire ws p ≠ y := by intro eq; rw [eq] at hq; simp [ends,mark,hq] at uy
    simp [wire,hx,hy,qx,qy,ends,mark,hq,inv,ne]

/-- Remove the unique edge at a port, exposing the neighbour and the untouched table. -/
def unplug (p : PortId) : WireTable → Option (PortId × WireTable)
  | [] => none
  | (x,y)::ws =>
    if p=x then some (y,ws) else if p=y then some (x,ws)
    else (unplug p ws).map fun (q,rest) => (q,(x,y)::rest)

theorem unplug_ends {a b : PortId} {ws rest : WireTable} (h : unplug a ws = some (b,rest)) (p : PortId) :
    ends p ws = mark p a + mark p b + ends p rest := by
  induction ws generalizing rest with
  | nil => contradiction
  | cons e ws ih =>
    obtain ⟨x,y⟩ := e
    simp only [unplug] at h
    split at h
    · rename_i hx; cases h; subst a; rfl
    split at h
    · rename_i hy; cases h; subst a; simp [ends,Nat.add_comm]
    cases he : unplug a ws with
    | none => simp [he] at h
    | some qr =>
      obtain ⟨q,r⟩ := qr
      simp only [he,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      have := ih he
      simp only [ends]; omega

/-- Wiring instructions act on the actual edge table. Splice contracts a closed
    wire to nothing when the two sockets already face each other. -/
inductive Edit where
  | disconnect (x y : PortId)
  | splice (x y : PortId)
  | move (x z : PortId)
  | link (x y : PortId)
  deriving DecidableEq, Repr

def Edit.run : Edit → WireTable → Option WireTable
  | .disconnect x y, ws => do
    let (q,rest) ← unplug x ws
    if q=y then some rest else none
  | .splice x y, ws => do
    let (a,rest) ← unplug x ws
    if a=y then some rest else
      let (b,tail) ← unplug y rest
      some ((a,b)::tail)
  | .move x z, ws => do
    let (a,rest) ← unplug x ws
    some ((z,a)::rest)
  | .link x y, ws => some ((x,y)::ws)

def Edit.removed (p : PortId) : Edit → Nat
  | .disconnect x y | .splice x y => mark p x + mark p y
  | .move x _ => mark p x
  | .link _ _ => 0

def Edit.added (p : PortId) : Edit → Nat
  | .link x y => mark p x + mark p y
  | .move _ z => mark p z
  | _ => 0

theorem Edit.account {op : Edit} {ws result : WireTable} (h : op.run ws = some result) (p : PortId) :
    ends p result + op.removed p = ends p ws + op.added p := by
  cases op with
  | link x y => cases h; simp [ends,removed,added]; omega
  | move x z =>
    cases hu : unplug x ws with
    | none => simp [run,hu] at h
    | some e =>
      obtain ⟨a,rest⟩ := e
      simp [run,hu] at h
      subst result
      rw [unplug_ends hu]; simp only [ends,removed,added]; omega
  | disconnect x y =>
    cases hu : unplug x ws with
    | none => simp [run,hu] at h
    | some e =>
      obtain ⟨a,rest⟩ := e
      by_cases ha : a=y
      · subst y; simp [run,hu] at h; subst result
        rw [unplug_ends hu]; simp only [removed,added]; omega
      · simp [run,hu,ha] at h
  | splice x y =>
    cases hu : unplug x ws with
    | none => simp [run,hu] at h
    | some e =>
      obtain ⟨a,rest⟩ := e
      by_cases ha : a=y
      · subst y; simp [run,hu] at h; subst result
        rw [unplug_ends hu]; simp only [removed,added]; omega
      · cases hv : unplug y rest with
        | none => simp [run,hu,ha,hv] at h
        | some e =>
          obtain ⟨b,tail⟩ := e
          simp [run,hu,ha,hv] at h; subst result
          rw [unplug_ends hu, unplug_ends hv]; simp only [ends,removed,added]; omega

def applyEdits : List Edit → WireTable → Option WireTable
  | [], ws => some ws
  | op::ops, ws => (op.run ws).bind (applyEdits ops)

theorem applyEdits_account {ops : List Edit} {ws result : WireTable} (h : applyEdits ops ws = some result)
    (p : PortId) : ends p result + (ops.map (Edit.removed p)).sum =
      ends p ws + (ops.map (Edit.added p)).sum := by
  induction ops generalizing ws with
  | nil => cases h; simp
  | cons op ops ih =>
    obtain ⟨mid,hop,ht⟩ := Option.bind_eq_some_iff.mp h
    have := op.account hop p
    have := ih ht
    simp only [List.map_cons,List.sum_cons]; omega
end WireTable

namespace CellVec
def get (v : CellVec) : CombKind → Nat
  | .bin .con0 => v.con0
  | .bin .con1 => v.con1
  | .bin .dup => v.dup
  | .era => v.era

def ofCounts (f : CombKind → Nat) : CellVec :=
  ⟨f (.bin .con0), f (.bin .con1), f (.bin .dup), f .era⟩

@[simp] theorem get_ofCounts (f : CombKind → Nat) (k : CombKind) : (ofCounts f).get k = f k := by
  cases k with | era => rfl | bin k => cases k <;> rfl
@[simp] theorem get_add (a b : CellVec) (k : CombKind) : (a+b).get k = a.get k + b.get k := by
  cases k with | era => rfl | bin k => cases k <;> rfl
theorem ext_get {a b : CellVec} (h : ∀ k, a.get k = b.get k) : a=b := by
  cases a; cases b
  exact CellVec.mk.injEq .. |>.mpr ⟨h (.bin .con0),h (.bin .con1),h (.bin .dup),h .era⟩
end CellVec

namespace Slot
open WireTable

def pins (p : PortId) : Slot → Nat
  | (_,none) => 0
  | (u,some .era) => mark p (u,0)
  | (u,some (.bin _)) => mark p (u,0) + mark p (u,1) + mark p (u,2)

def capacity (xs : List Slot) (p : PortId) := (xs.map (pins p)).sum

private theorem pins_le_key (p : PortId) (s : Slot) : pins p s ≤ (if s.1=p.1 then 1 else 0) := by
  obtain ⟨v,i⟩ := p
  obtain ⟨u,_ | k⟩ := s
  · simp [pins]
  by_cases e : u=v
  · subst v
    obtain ⟨i,hi⟩ := i
    have h : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases h with rfl | rfl | rfl <;> cases k <;> simp +decide [pins,mark,Prod.mk.injEq]
  · cases k <;> simp [pins,mark,Ne.symm e]

theorem capacity_le (xs : List Slot) (p : PortId) : capacity xs p ≤ (xs.map Prod.fst).count p.1 := by
  induction xs with
  | nil => simp [capacity]
  | cons s xs ih =>
    have h := pins_le_key p s
    simp only [capacity,List.map_cons,List.sum_cons,List.count_cons] at *
    by_cases eq : s.1=p.1 <;> simp [eq] at * <;> omega
end Slot

/-- Finite address map with explicit free slots, edge table and bath. -/
structure ArenaData where
  slots : List Slot
  edges : WireTable
  bath : CellVec
  deriving DecidableEq, Repr

namespace ArenaData
def live (a : ArenaData) (p : PortId) := Slot.capacity a.slots p = 1
def wire (a : ArenaData) := a.edges.wire

def liveCellCounts (a : ArenaData) := CellVec.ofCounts fun k => (a.slots.map Prod.snd).count (some k)
def mass (a : ArenaData) := a.liveCellCounts + a.bath

structure Valid (a : ArenaData) : Prop where
  keys : ∀ u, (a.slots.map Prod.fst).count u ≤ 1
  cover : ∀ p, WireTable.ends p a.edges = Slot.capacity a.slots p

theorem Valid.links {a : ArenaData} (h : a.Valid) {p : PortId} (hp : a.live p) :
    a.live (a.wire p) ∧ a.wire (a.wire p) = p ∧ a.wire p ≠ p := by
  obtain ⟨hl,inv,ne⟩ := WireTable.reciprocal (ws := a.edges)
    (fun i => by rw [h.cover]; exact Nat.le_trans (Slot.capacity_le _ _) (h.keys _))
    ((h.cover p).trans hp)
  exact ⟨(h.cover _).symm.trans hl,inv,ne⟩
end ArenaData

structure PortArena extends ArenaData where
  valid : toArenaData.Valid

namespace PortArena
theorem wire_involutive (a : PortArena) {p : PortId} (hp : a.live p) :
    a.wire (a.wire p) = p := (a.valid.links hp).2.1
theorem no_self_wire (a : PortArena) {p : PortId} (hp : a.live p) :
    a.wire p ≠ p := (a.valid.links hp).2.2
end PortArena

/-- Local slot charts. A firing selects these entries up to a permutation of
    the finite address map. The context can contain any graph, including wires
    between auxiliary ports of the redex itself. -/
inductive PortRule where
  | anni (k : BinKind) (u v : Nat)
  | eras (k : BinKind) (u v a b : Nat)
  | void (u v : Nat)
  | comm (k l : BinKind) (u v a b c d : Nat)
  deriving DecidableEq, Repr

namespace PortRule
open WireTable
private abbrev cell (u : Nat) (k : CombKind) : Slot := (u,some k)
private abbrev free (u : Nat) : Slot := (u,none)

def before : PortRule → List Slot
  | .anni k u v => [cell u (.bin k),cell v (.bin k)]
  | .void u v => [cell u .era,cell v .era]
  | .eras k u v a b => [cell u (.bin k),cell v .era,free a,free b]
  | .comm k l u v a b c d => [cell u (.bin k),cell v (.bin l),free a,free b,free c,free d]

def after : PortRule → List Slot
  | .anni _ u v | .void u v => [free u,free v]
  | .eras _ u v a b => [free u,free v,cell a .era,cell b .era]
  | .comm k l u v a b c d => [free u,free v,cell a (.bin l),cell b (.bin l),cell c (.bin k),cell d (.bin k)]

def edits : PortRule → List Edit
  | .void u v => [.disconnect (u,0) (v,0)]
  | .anni _ u v => [.disconnect (u,0) (v,0), .splice (u,1) (v,1), .splice (u,2) (v,2)]
  | .eras _ u v a b => [.disconnect (u,0) (v,0), .move (u,1) (a,0), .move (u,2) (b,0)]
  | .comm _ _ u v a b c d =>
    [.disconnect (u,0) (v,0),
     .move (u,1) (a,0), .move (u,2) (b,0), .move (v,1) (c,0), .move (v,2) (d,0),
     .link (a,1) (c,1), .link (a,2) (d,1), .link (b,1) (c,2), .link (b,2) (d,2)]

def refund : PortRule → List CombKind
  | .anni k .. => [.bin k,.bin k]
  | .eras k .. => [.bin k]
  | .void .. => [.era,.era]
  | .comm .. => []

def borrow : PortRule → List CombKind
  | .eras .. => [.era]
  | .comm k l .. => [.bin k,.bin l]
  | _ => []

def allowed : PortRule → Prop
  | .comm k l .. => k ≠ l
  | _ => True

def settle (r : PortRule) (bath : CellVec) : CellVec :=
  CellVec.ofCounts fun k => bath.get k - r.borrow.count k + r.refund.count k

/-- A framed local rewrite. Its guards concern the input slots, principal
    connection, and available monomers. The result uses the computed wire edits. -/
inductive Fires (r : PortRule) (a : ArenaData) : ArenaData → Prop where
  | apply (rest : List Slot) (ws : WireTable)
      (slots : a.slots.Perm (r.before ++ rest)) (rule : r.allowed)
      (funded : ∀ k, r.borrow.count k ≤ a.bath.get k)
      (run : applyEdits r.edits a.edges = some ws) :
      Fires r a ⟨r.after ++ rest,ws,r.settle a.bath⟩

private theorem pin_account (r : PortRule) (p : PortId) :
    Slot.capacity r.after p + (r.edits.map (Edit.removed p)).sum =
    Slot.capacity r.before p + (r.edits.map (Edit.added p)).sum := by
  cases r <;> simp [Slot.capacity,Slot.pins,before,after,edits,Edit.removed,Edit.added] <;> omega

private theorem cells_account (r : PortRule) (k : CombKind) :
    (r.after.map Prod.snd).count (some k) + r.refund.count k =
    (r.before.map Prod.snd).count (some k) + r.borrow.count k := by
  cases r <;> simp [before,after,refund,borrow,List.count_cons] <;> omega

private theorem same_keys (r : PortRule) : r.after.map Prod.fst = r.before.map Prod.fst := by cases r <;> rfl

/-- A firing keeps the arena valid and keeps live cells plus bath constant. The
    result of `Fires` is computed from the `after`, `edits` and `settle` tables,
    so mass conservation is a checked property of those tables
    (`cells_account`) together with the `funded` guard, and validity follows
    from the per-port accounting of the wire edits (`pin_account`). -/
theorem Fires.preserves {r : PortRule} {a b : ArenaData} (step : r.Fires a b) (h : a.Valid) :
    b.Valid ∧ b.mass = a.mass := by
  cases step with
  | apply rest ws hs _ funded run =>
    constructor
    · constructor
      · intro u
        have eq := (hs.map Prod.fst).count_eq u
        simp only [List.map_append] at eq ⊢
        rw [same_keys,← eq]; exact h.keys u
      · intro p
        have frame := hs.map (Slot.pins p)
        have sumEq {x y : List Nat} (e : x.Perm y) : x.sum=y.sum := by
          induction e <;> simp_all [Nat.add_left_comm]
        have src := sumEq frame
        simp only [List.map_append,List.sum_append] at src
        have eq := applyEdits_account run p
        have localPins := pin_account r p
        rw [h.cover] at eq
        simp only [Slot.capacity,List.map_append,List.sum_append] at *
        omega
    · apply CellVec.ext_get
      intro k
      have eq := (hs.map Prod.snd).count_eq (some k)
      have localCells := cells_account r k
      have budget := funded k
      simp only [List.map_append,List.count_append] at eq
      simp only [ArenaData.mass, CellVec.get_add, ArenaData.liveCellCounts, settle, CellVec.get_ofCounts,
        List.map_append,List.count_append]
      omega

end PortRule

namespace PortRule

/-- Select actual entries by address and occupancy. A second request for the
    same slot fails in a valid arena, as does allocation at an occupied slot. -/
def selectSlots : List Slot → List Slot → Option (List Slot)
  | [], xs => some xs
  | s::ss, xs => if s ∈ xs then selectSlots ss (xs.erase s) else none

theorem selectSlots_perm {wanted xs rest : List Slot} (h : selectSlots wanted xs = some rest) :
    xs.Perm (wanted++rest) := by
  induction wanted generalizing xs with
  | nil => cases h; exact .refl _
  | cons s ss ih =>
    simp only [selectSlots] at h
    split at h
    · rename_i hm
      exact (List.perm_cons_erase hm).trans (.cons s (ih h))
    · contradiction

instance (r : PortRule) : Decidable r.allowed := by cases r <;> unfold allowed <;> infer_instance

private instance (P : CombKind → Prop) [∀ k, Decidable (P k)] : Decidable (∀ k, P k) :=
  decidable_of_iff (P (.bin .con0) ∧ P (.bin .con1) ∧ P (.bin .dup) ∧ P .era) (by
    constructor
    · rintro ⟨a,b,c,d⟩ (_|_)
      · rename_i k; cases k <;> assumption
      · exact d
    · intro h; exact ⟨h _,h _,h _,h _⟩)

def execute (r : PortRule) (a : ArenaData) : Option {b // r.Fires a b} :=
  if hr : r.allowed then
    if hf : ∀ k, r.borrow.count k ≤ a.bath.get k then
      match hs : selectSlots r.before a.slots with
      | none => none
      | some rest =>
        match hw : WireTable.applyEdits r.edits a.edges with
        | none => none
        | some ws => some ⟨_,.apply rest ws (selectSlots_perm hs) hr hf hw⟩
    else none
  else none

def fire? (r : PortRule) (a : PortArena) : Option PortArena :=
  (r.execute a.toArenaData).map fun ⟨b,step⟩ => ⟨b,(step.preserves a.valid).1⟩

/-- `fire?` only returns arenas related by `Fires`. It is built that way:
    `execute` returns the result together with its `Fires` proof. -/
theorem fire?_sound {r : PortRule} {a b : PortArena} (h : r.fire? a = some b) :
    r.Fires a.toArenaData b.toArenaData := by
  unfold fire? at h
  cases he : r.execute a.toArenaData with
  | none => simp [he] at h
  | some v => rw [he] at h; cases h; exact v.property
end PortRule

def anniStep (a : PortArena) (k : BinKind) (u v : Nat) := (PortRule.anni k u v).fire? a
def erasStep (a : PortArena) (k : BinKind) (u v x y : Nat) := (PortRule.eras k u v x y).fire? a
def voidStep (a : PortArena) (u v : Nat) := (PortRule.void u v).fire? a
def commStep (a : PortArena) (k l : BinKind) (u v x y z t : Nat) := (PortRule.comm k l u v x y z t).fire? a

/-- For the executable `fire?` on the four rules ANNI, ERAS, VOID and COMM: a
    successful step leaves a fixed-point-free wire involution on live ports and
    the same four-component total of live cells plus bath. This is
    `Fires.preserves` through `fire?_sound`. The arena is a Lean model, with no
    extraction or refinement link to the Rust reducer. -/
theorem concrete_step_conservation {r : PortRule} {a b : PortArena} (h : r.fire? a = some b)
    {initialMass : CellVec} (hm : a.liveCellCounts + a.bath = initialMass) :
    (∀ p, b.live p → b.live (b.wire p) ∧ b.wire (b.wire p) = p ∧ b.wire p ≠ p) ∧
    b.liveCellCounts + b.bath = initialMass := by
  obtain ⟨valid,mass⟩ := (PortRule.fire?_sound h).preserves a.valid
  exact ⟨fun _ hp => valid.links hp,mass.trans hm⟩

/-- Connectivity regressions distinguish pin permutations with the same end
    counts. The four boundary neighbours have distinct addresses. -/
private def boundaryWires : WireTable :=
  [((0,0),(1,0)),((0,1),(6,0)),((0,2),(7,0)),((1,1),(8,0)),((1,2),(9,0))]

theorem anni_boundary_exact :
    WireTable.applyEdits (PortRule.anni .dup 0 1).edits boundaryWires =
      some [((7,0),(9,0)),((6,0),(8,0))] := by decide

theorem comm_square_exact :
    let r := PortRule.comm .con0 .dup 0 1 2 3 4 5
    (WireTable.applyEdits r.edits boundaryWires).map (fun ws =>
      [(2,0),(3,0),(4,0),(5,0),(2,1),(2,2),(3,1),(3,2)].map ws.wire) =
      some [(6,0),(7,0),(8,0),(9,0),(4,1),(5,1),(4,2),(5,2)] := by decide

theorem anni_internal_path :
    let ws : WireTable := [((0,0),(1,0)),((0,1),(6,0)),((1,1),(0,2)),((1,2),(9,0))]
    WireTable.applyEdits (PortRule.anni .dup 0 1).edits ws = some [((6,0),(9,0))] := by decide

namespace ArenaData

private def enumeratePins : Slot → List PortId
  | (_,none) => []
  | (u,some .era) => [(u,0)]
  | (u,some (.bin _)) => [(u,0),(u,1),(u,2)]

private def enumerateEnds (ws : WireTable) := ws.flatMap fun (a,b) => [a,b]

private theorem count_cons_port (p q : PortId) (xs : List PortId) :
    (q::xs).count p = WireTable.mark p q + xs.count p := by
  by_cases h : p=q
  · subst q; simp [WireTable.mark,Nat.add_comm]
  · simp [WireTable.mark,h,Ne.symm h]

private theorem count_ends (ws : WireTable) (p : PortId) :
    (enumerateEnds ws).count p = ws.ends p := by
  induction ws with
  | nil => rfl
  | cons e ws ih =>
    obtain ⟨x,y⟩ := e
    simp only [enumerateEnds,List.flatMap_cons,List.cons_append,List.nil_append,count_cons_port,
      WireTable.ends] at *
    rw [ih]; omega

private theorem count_pins (ss : List Slot) (p : PortId) :
    (ss.flatMap enumeratePins).count p = Slot.capacity ss p := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [List.flatMap_cons,List.count_append,ih]
    simp only [Slot.capacity,List.map_cons,List.sum_cons]
    congr 1
    obtain ⟨u,_|k⟩ := s
    · rfl
    cases k <;> simp only [enumeratePins,Slot.pins,count_cons_port,List.count_nil,Nat.add_zero] <;> omega

/-- A decidable constructor from a raw finite slot map and undirected table.
    Counts prove equivalence to the pointwise matching specification. -/
theorem valid_iff (a : ArenaData) : a.Valid ↔
    (a.slots.map Prod.fst).Nodup ∧ (enumerateEnds a.edges).Perm (a.slots.flatMap enumeratePins) := by
  rw [List.nodup_iff_count,List.perm_iff_count]
  simp only [count_ends,count_pins]
  exact ⟨fun h => ⟨h.keys,h.cover⟩, fun ⟨k,c⟩ => ⟨k,c⟩⟩

instance (a : ArenaData) : Decidable a.Valid := decidable_of_iff _ a.valid_iff.symm

def certify (a : ArenaData) : Option PortArena := if h : a.Valid then some ⟨a,h⟩ else none

end ArenaData

/-- A full finite-bath COMM firing through the public entry point. All four
    outside neighbours are erasers and the two borrowed species exhaust the bath. -/
theorem comm_execution :
    let src : ArenaData := ⟨(PortRule.comm .con0 .dup 0 1 2 3 4 5).before ++
      [6,7,8,9].map (fun i => (i,some .era)), boundaryWires, ⟨1,0,1,0⟩⟩
    ((src.certify.bind fun a => commStep a .con0 .dup 0 1 2 3 4 5).map
      fun b => (b.liveCellCounts,b.bath,b.wire (2,2))) =
      some (⟨2,0,2,4⟩,⟨0,0,0,0⟩,(5,1)) := by decide

/-- The other three arena entry points refund resources and expose the predicted
    neighbours, including the internal auxiliary wire in the ERAS example. -/
theorem anni_eras_void_execution :
    let n : ArenaData := ⟨(PortRule.anni .dup 0 1).before ++
      [6,7,8,9].map (fun i => (i,some .era)),boundaryWires,CellVec.zero⟩
    let e : ArenaData := ⟨(PortRule.eras .con1 0 1 2 3).before,
      [((0,0),(1,0)),((0,1),(0,2))],⟨0,0,0,1⟩⟩
    let v : ArenaData := ⟨(PortRule.void 2 3).before,[((2,0),(3,0))],CellVec.zero⟩
    ((n.certify.bind fun a => anniStep a .dup 0 1).map
      fun b => (b.liveCellCounts,b.bath,b.wire (6,0))) = some (⟨0,0,0,4⟩,⟨0,0,2,0⟩,(8,0)) ∧
    ((e.certify.bind fun a => erasStep a .con1 0 1 2 3).map
      fun b => (b.liveCellCounts,b.bath,b.wire (2,0))) = some (⟨0,0,0,2⟩,⟨0,1,0,0⟩,(3,0)) ∧
    ((v.certify.bind fun a => voidStep a 2 3).map
      fun b => (b.liveCellCounts,b.bath,b.edges)) = some (CellVec.zero,⟨0,0,0,2⟩,[]) := by
  exact ⟨rfl,rfl,rfl⟩

end Alchemy
