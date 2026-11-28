/-
# Alchemy.Conservation

Standalone Lean 4 proofs for elementary MLL reduction, the Figure 7 leaf splice,
its inverse with selected cut sites, and the finite-bath template ledger.
The finite port arena and its four local rewrites are in PortGraph.lean.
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

end MllVessel

/-! ## 3. Theorem 2: Fontana's Figure 7 Rule (Rule B) and the Water-Lock Theorem -/

/-- A cut-free MLL molecule represented by its ordered conclusion formulas and a
    fixed-point-free involutive pairing on the flattened literal positions
    `0 .. totalLeaves - 1`. -/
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

/-- A perfect matching of complementary signed leaves. -/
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
    if f = ψ ∧ h = ψ.dual ∧ a.partner.length = ψ.leaves + width g ∧
        b.partner.length = ψ.leaves + width d ∧ head_exits a ψ.leaves ∧ head_exits b ψ.leaves then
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

/-! ### General Water-Lock Theorem for Fontana's Figure 7 Rule -/

-- FIG7 PROOFS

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
  have hl := t.size
  rw [MllFormula.dual_leaves] at he hl
  simp [fig7SpliceHead, s.head, t.head, s.size, hl, s.exits, he]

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

/-- Split after the supplied left forest, following the primary's wires to
    obtain the right tips. The final check rejects incomplete cuts, wrong
    water species, and incompatible assignments of repeated literals. -/
def fig7Hydrolyze [DecidableEq α] (f : MllFormula α) (g d : Forest α)
    (ends : List Nat) (p w : ProofNetMol α) : Option (ProofNetMol α × ProofNetMol α) :=
  let far := ends.map fun i => p.mate i - width g
  let a := reattach f g ends p.mate
  let b := reattach f.dual d far fun i => p.mate (width g+i) - width g
  if ends.length = f.leaves ∧ a.WellFormed ∧ b.WellFormed ∧
      fig7SpliceHead f a b = some (p,w) then some (a,b) else none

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

theorem fig7_hydrolysis_roundtrip [DecidableEq α] {f : MllFormula α} {g d : Forest α}
    {a b : ProofNetMol α} (s : Site f g a) (t : Site f.dual d b) :
    fig7Hydrolyze f g d (tips f.leaves a) (primary f.leaves g d a b) (etaIdentity f) =
      some (a,b) := by
  let n := f.leaves
  let p := primary n g d a b
  have eb := t.exits
  rw [MllFormula.dual_leaves] at eb
  have far : ((tips n a).map fun i => p.mate i - width g) = tips f.dual.leaves b := by
    rw [MllFormula.dual_leaves]
    apply List.ext_getElem (by simp [tips,n])
    intro k hk _
    simp [tips] at hk
    change k < n at hk
    have ea := s.exits ⟨k,hk⟩
    have ba := (s.edge (i := k) (by omega)).1
    have inv := (s.edge (i := k) (by omega)).2.1
    change n ≤ a.mate k at ea
    have eq : n+(a.mate k-n) = a.mate k := by omega
    have hg : a.mate k-n < width g := by change a.mate k < n+width g at ba; omega
    simp only [tips, tabulate, List.getElem_map,List.getElem_range]
    rw [primary_left hg,eq,inv,ite_eq_left hk]
    omega
  have ha : reattach f g (tips n a) p.mate = a := by
    apply reattach_inverse s
    intro i hi h
    rw [primary_left hi,ite_eq_right (Nat.not_lt.mpr h)]
  have hb : reattach f.dual d (tips f.dual.leaves b) (fun i => p.mate (width g+i)-width g) = b := by
    apply reattach_inverse t
    intro i hi h
    rw [MllFormula.dual_leaves] at h ⊢
    rw [primary_right hi,ite_eq_right (Nat.not_lt.mpr h)]
    dsimp [n]; omega
  unfold fig7Hydrolyze
  change (if _ then _ else _) = _
  change (if (tips n a).length = n ∧ _ ∧ _ ∧ _ then _ else _) = _
  rw [show ((tips n a).map fun i => (primary f.leaves g d a b).mate i - width g) = _ from far]
  rw [ha,hb]
  simp [tips,s.wf,t.wf,s.fire t,n]

theorem hydrolysis_sound [DecidableEq α] {f : MllFormula α} {g d : Forest α} {ends : List Nat}
    {p w a b : ProofNetMol α} (h : fig7Hydrolyze f g d ends p w = some (a,b)) :
    a.WellFormed ∧ b.WellFormed ∧ fig7SpliceHead f a b = some (p,w) := by
  simp only [fig7Hydrolyze] at h
  split at h
  · rename_i hc
    cases h
    exact hc.2
  · contradiction

/-- Independently executable reverse channel for the very same selected collision. -/
theorem Fig7Event.reverse [DecidableEq α] {u v : List (ProofNetMol α)}
    (e : Fig7Event u v) :
    fig7Hydrolyze e.f e.g e.d (tips e.f.leaves e.a) e.p e.w = some (e.a,e.b) ∧
    VesselEquiv v (e.p::e.w::e.rest) ∧ VesselEquiv (e.a::e.b::e.rest) u := by
  have h := e.fire
  rw [e.left.fire e.right] at h
  obtain ⟨hp,hw⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨hp ▸ hw ▸ fig7_hydrolysis_roundtrip e.left e.right,e.output.symm,e.input.symm⟩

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

/-- Forward and reverse are per selected channel. Usually j=1. Two noncanonical
    matchings can also cancel to water, producing j=2 and rates p² and q². -/
inductive ReversibleFig7 [DecidableEq α] (p q : Nat) :
    List (ProofNetMol α) → List (ProofNetMol α) → Nat → Nat → Prop where
  | ester {u v} (e : Fig7Event u v) (hc : ¬ VesselEquiv u v) :
    ReversibleFig7 p q u v (p^(countEta v-countEta u)) (q^(countEta v-countEta u))
  | hydro {u v} (e : Fig7Event u v) (hc : ¬ VesselEquiv u v)
      (run : fig7Hydrolyze e.f e.g e.d (tips e.f.leaves e.a) e.p e.w = some (e.a,e.b)) :
    ReversibleFig7 p q v u (q^(countEta v-countEta u)) (p^(countEta v-countEta u))

theorem ReversibleFig7.reverse [DecidableEq α] {p q r s : Nat} {u v : List (ProofNetMol α)}
    (h : ReversibleFig7 p q u v r s) : ReversibleFig7 p q v u s r := by
  cases h with
  | ester e hc => exact .hydro e hc e.reverse.1
  | hydro e hc _ => exact .ester e hc

theorem ReversibleFig7.balance [DecidableEq α] {p q r s : Nat} {u v : List (ProofNetMol α)}
    (h : ReversibleFig7 p q u v r s) : gibbsWeight p q u * r = gibbsWeight p q v * s := by
  cases h with
  | ester e hc =>
    have := e.water_gain hc
    exact balance_of_gain p q e.length_eq (by omega)
  | hydro e hc _ =>
    have := e.water_gain hc
    exact (balance_of_gain p q e.length_eq (by omega)).symm

theorem exact_pairwise_detailed_balance [DecidableEq α] {u v : List (ProofNetMol α)}
    (p q : Nat) (e : Fig7Event u v) (gain : countEta v = countEta u + 1) :
    ReversibleFig7 p q u v p q ∧ ReversibleFig7 p q v u q p ∧
      gibbsWeight p q u * p = gibbsWeight p q v * q := by
  have hc : ¬ VesselEquiv u v := fun h => by have := h.statistics.2; omega
  have j : countEta v-countEta u = 1 := by omega
  have h := ReversibleFig7.ester (p := p) (q := q) e hc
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
end Alchemy
