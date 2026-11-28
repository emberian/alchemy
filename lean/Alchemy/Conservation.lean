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

/-- Elementary steps of Rule A. -/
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

/-- **Theorem 1a:** Every step of Rule A strictly conserves `netCharge(φ)` for every
    formula `φ`, and strictly conserves `gateAsymmetry = G_⊗ - G_⅋`. -/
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

/-- Closing all initiated cuts spends at least 3ℓ−2 units per cut, including
    any extra loop losses. Both extinction bounds follow on actual traces. -/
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

/-- Success on arbitrary raw tables certifies both input and output matchings. -/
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

/-- Every dual wire has precisely one positive endpoint. Counting those endpoints
    avoids division and also works as an additive statistic on open forests. -/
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

/-- Forward and reverse are per selected channel. Usually j=1. Two noncanonical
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

/-- Detailed balance for any finite paired lists, in any enumeration order.
    Each occurrence of a channel contributes its rate to its ordered state pair. -/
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

/-- Kolmogorov/Wegscheider, also for paths closed up to exchange. -/
theorem closed_cycle_rates [DecidableEq α] {u v : List (ProofNetMol α)} {p q r s : Nat}
    (hp : 0 < p) (hq : 0 < q) (h : ReversiblePath p q u v r s) (closed : VesselEquiv u v) :
    r = s := by
  have eq := h.balance
  have same : gibbsWeight p q u = gibbsWeight p q v := by
    simp [gibbsWeight,closed.statistics.1,closed.statistics.2]
  rw [← same] at eq
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.pow_pos hp) (Nat.pow_pos hq)) eq

/-- Two identical atoms make a transposed matching possible on each reactant.
    Both transpositions cancel in the primary. This forbids assigning constant
    rates p,q to *all* changed events with the stated weight for general p≠q. -/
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

/-- **Theorem 3a (Reduced-Net Port-Cell Topological Identity):**
    In any reduced interaction net (zero principal-to-principal cuts), partitioning
    principal ports (`n_γ0 + n_γ1 + n_δ + n_ε = w_pa + f_prin`) and auxiliary ports
    (`2*(n_γ0 + n_γ1 + n_δ) = w_pa + 2*w_aa + f_aux`) forces:
    `n_γ0 + n_γ1 + n_δ - n_ε = 2*w_aa + f_aux - f_prin`. -/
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

/-- **Theorem 3c (Exact Stoichiometry of Template Duplication `Δ + M → M + M`):**
    For any reduced `δ`-free 1-port active package `M = ⟨a₀, a₁, 0, e⟩` (`f_prin = 1,
    f_aux = 0`) with internal wiring `(w_pa, w_aa)` satisfying the Port-Cell
    hypotheses, `2 * w_aa + e = a₀ + a₁ + 1` (so `ANNI-δ` refunds all `a₀ + a₁`
    borrowed `δ`-cells plus `Δ`'s own `δ`-cell, `ΔB_δ = +1`), and the post-cleavage
    state `{M, M}` with bath `⟨b₀ + 1 - a₀, b₁ + 1 - a₁, bd + 1, be - e⟩` has the
    exact same 4-component cell mass as the initial state `{Δ, M}`! -/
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
