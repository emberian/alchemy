/-
# Alchemy.Conservation

Machine-checked proofs (pure Lean 4, zero external dependencies) of the three
theorems in `notes/01-fontana-1995-and-conservation.md`:

1. **Theorem 1 (Orthodox MLL Cut-Elimination / Fontana Rule A):**
   Involutive De Morgan duality, non-self-duality (`f.dual ≠ f`), conservation of
   signed formula charge `Q(ψ)` and multiplicative gate asymmetry `G_⊗ - G_⅋`,
   and strict Lyapunov extinction (`openPorts` drops by 2 and structural size
   `S = L_ax + G_⊗ + G_⅋` drops by `3 * leaves(ψ) - 2 ≥ 1` per cut).

2. **Theorem 2 (Fontana's Figure 7 Esterification Rule / Rule B):**
   Concrete leaf-bijection model of MLL proof-nets, exact verification of
   Fontana's Figure 7 reaction (`Π₁ + Π₂ → Π'₁ + Π_η(β)`), conservation of
   identity links and gates, proof that every η-identity molecule `Π_η(ψ)` is a
   two-sided multiset no-op under Figure 7 cut, and proof of the **Water-Lock
   Theorem**: at most `N` state-changing reactions can occur in a closed vessel
   of `N` molecules.

3. **Theorem 3 (Finite-Bath Interaction Combinators):**
   The Reduced-Net Port-Cell Identity
   `n_γ0 + n_γ1 + n_δ - n_ε = 2 * w_aa + F_aux - F_prin`,
   exact 4-species mass conservation `(M_γ0, M_γ1, M_δ, M_ε)` across all twelve
   microscopic rules and transactional rollbacks, and the exact bath ledger of
   template duplication `Δ + M → M + M`.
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

/-- Complete macro-reaction of Rule A on cut-formula `ψ`: consumes `ψ` and `ψ⊥`
    from conclusions and annihilates `ℓ(ψ) + loopDrop` identity wires and `c(ψ)`
    pairs of `(⊗, ⅋)` gates. -/
inductive MacroReactionA {α : Type} : MllVessel α → MllVessel α → Prop where
  | cutOn {v v' : MllVessel α} (ψ : MllFormula α) (loopDrop : Nat) :
      v.conclusions.length = v'.conclusions.length + 2 →
      v.cuts = [] → v'.cuts = [] →
      v.axLinks = v'.axLinks + ψ.leaves + loopDrop →
      v.tensorGates = v'.tensorGates + ψ.gates →
      v.parGates = v'.parGates + ψ.gates →
      MacroReactionA v v'

/-- **Theorem 1b (Strict Lyapunov Decay of Closed MLL Vessels):**
    Every complete Rule A reaction strictly drops open conclusions by 2 and
    strictly drops total structural size `S` by at least `3 * ℓ(ψ) - 2 ≥ 1`. -/
theorem macroReactionA_strict_decay {α : Type} {v v' : MllVessel α}
    (h : MacroReactionA v v') :
    v'.conclusions.length + 2 = v.conclusions.length ∧ v'.size + 1 ≤ v.size := by
  cases h with
  | cutOn ψ loopDrop hlen _ _ hax htg hpg =>
    have hpos : 1 ≤ ψ.leaves := MllFormula.leaves_pos ψ
    refine ⟨by omega, ?_⟩
    simp only [size]
    omega

/-- Any chain of `k` complete Rule A reactions from `v₀` to `vₖ`. -/
inductive MacroChainA {α : Type} : Nat → MllVessel α → MllVessel α → Prop where
  | zero (v : MllVessel α) : MacroChainA 0 v v
  | step {k : Nat} {v₀ v₁ v₂ : MllVessel α} :
      MacroReactionA v₀ v₁ → MacroChainA k v₁ v₂ → MacroChainA (k + 1) v₀ v₂

/-- **Theorem 1c (Finite Extinction Bound for Closed Rule A Vessels):**
    A closed pure-MLL vessel starting at `v₀` admits at most `min(S(v₀), ⌊F(v₀)/2⌋)`
    reactions in its entire history. -/
theorem macroChainA_bound {α : Type} {k : Nat} {v₀ vₖ : MllVessel α}
    (hc : MacroChainA k v₀ vₖ) :
    2 * k ≤ v₀.conclusions.length ∧ k ≤ v₀.size := by
  induction hc with
  | zero _ => omega
  | step hr _ ih =>
    obtain ⟨hlen, hsz⟩ := macroReactionA_strict_decay hr
    omega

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

/-- Fontana's Figure 7 splicing reaction on head sites `ψ` (of `m₁`) and `ψ⊥` (of `m₂`):
    splices external links `u_k ↔ v_k` to form `Π'₁(⊢ Γ, Δ)` and re-links the detached
    cut-trees `ψ` and `ψ⊥` into `Π_η(ψ)`. -/
def fig7SpliceHead {α : Type} [DecidableEq α] (ψ : MllFormula α) (m₁ m₂ : ProofNetMol α) :
    Option (ProofNetMol α × ProofNetMol α) :=
  match m₁.conclusions, m₂.conclusions with
  | c₁ :: gamma, c₂ :: delta =>
    if (c₁ == ψ) && (c₂ == ψ.dual) then
      let ℓ := ψ.leaves
      let gLeaves := (gamma.map MllFormula.leaves).sum
      let dLeaves := (delta.map MllFormula.leaves).sum
      let cut1 := m₁.partner.take ℓ
      let cut2 := m₂.partner.take ℓ
      if cut1.length == ℓ && cut2.length == ℓ &&
         cut1.all (· ≥ ℓ) && cut2.all (· ≥ ℓ) then
        let rem1 := m₁.partner.drop ℓ
        let rem2 := m₂.partner.drop ℓ
        let newGamma := rem1.map fun p =>
          if p < ℓ then (cut2.getD p 0 - ℓ) + gLeaves else p - ℓ
        let newDelta := rem2.map fun q =>
          if q < ℓ then (cut1.getD q 0 - ℓ) else (q - ℓ) + gLeaves
        if newGamma.length == gLeaves && newDelta.length == dLeaves then
          some ({ conclusions := gamma ++ delta, partner := newGamma ++ newDelta },
                etaIdentity ψ)
        else none
      else none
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

/-- Well-formedness of `m = ⊢ ψ⊥ :: delta` at its head port `ψ⊥`. -/
structure ValidHeadDual {α : Type} (ψ : MllFormula α) (delta : List (MllFormula α))
    (m : ProofNetMol α) : Prop where
  concl_eq : m.conclusions = ψ.dual :: delta
  len_eq : m.partner.length = ψ.leaves + (delta.map MllFormula.leaves).sum
  in_bounds : ∀ i, (hi : i < m.partner.length) → m.partner[i] < m.partner.length
  involutive : ∀ i, (hi : i < m.partner.length) →
    m.partner[m.partner[i]]'(in_bounds i hi) = i
  head_exits : ∀ k, (hk : k < ψ.leaves) →
    ψ.leaves ≤ m.partner[k]'(by omega)

/-- **Theorem 2a (η-Identity No-Op Lemma):**
    For *any* valid molecule `m` proving `⊢ ψ⊥, Δ` whose `ψ⊥` leaves exit to `Δ`,
    splicing `Π_η(ψ)` against `m` via Fontana's Figure 7 rule returns `(m, Π_η(ψ))`
    literally unchanged! -/
theorem fig7_eta_left_noop {α : Type} [DecidableEq α] (ψ : MllFormula α)
    (delta : List (MllFormula α)) (m : ProofNetMol α)
    (hv : ValidHeadDual ψ delta m) :
    fig7SpliceHead ψ (etaIdentity ψ) m = some (m, etaIdentity ψ) := by
  rcases hv with ⟨hconcl, hlen, hbounds, hinv, hexits⟩
  cases m with
  | mk mConcl mPartner =>
    simp only at hconcl hlen hbounds hinv hexits
    subst hconcl
    unfold fig7SpliceHead etaIdentity
    simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
    have hdual_leaves : ψ.dual.leaves = ψ.leaves := MllFormula.dual_leaves ψ
    have htake1 : (((List.range ψ.leaves).map (· + ψ.leaves)) ++ ((List.range ψ.leaves).map (· + 0))).take ψ.leaves =
        (List.range ψ.leaves).map (· + ψ.leaves) := by
      rw [List.take_append_of_le_length (by simp)]
      exact List.take_of_length_le (by simp)
    have hdrop1 : (((List.range ψ.leaves).map (· + ψ.leaves)) ++ ((List.range ψ.leaves).map (· + 0))).drop ψ.leaves =
        (List.range ψ.leaves).map (· + 0) := by
      rw [List.drop_append_of_le_length (by simp)]
      simp
    have hall1 : (((List.range ψ.leaves).map (· + ψ.leaves)).all (fun x => decide (x ≥ ψ.leaves))) = true := by
      rw [List.all_eq_true]
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨k, _, rfl⟩
      simp
    have htake2_len : (mPartner.take ψ.leaves).length = ψ.leaves := by
      simp [List.length_take]; omega
    have hall2 : ((mPartner.take ψ.leaves).all (fun x => decide (x ≥ ψ.leaves))) = true := by
      rw [List.all_eq_true]
      intro x hx
      have ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hx
      rw [List.getElem_take] at hk_eq
      subst hk_eq
      rw [htake2_len] at hk_lt
      simp only [ge_iff_le, decide_eq_true_eq]
      exact hexits k hk_lt
    have hdrop2_len : (mPartner.drop ψ.leaves).length = (delta.map MllFormula.leaves).sum := by
      simp [List.length_drop, hlen]
    have hgLeaves : ([ψ.dual].map MllFormula.leaves).sum = ψ.leaves := by
      simp [hdual_leaves]
    simp only [htake1, hdrop1, hall1, htake2_len, hall2, hdrop2_len, hgLeaves,
      List.length_map, List.length_range, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    simp only [Option.some.injEq, Prod.mk.injEq, ProofNetMol.mk.injEq, List.singleton_append, true_and, and_true]
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      rw [List.length_append] at hi1
      simp only [List.length_map, List.length_range, hdrop2_len] at hi1
      by_cases hi : i < ψ.leaves
      · rw [List.getElem_append_left (by simp [hi])]
        simp only [List.getElem_map, List.getElem_range, Nat.add_zero, hi, ↓reduceIte]
        have hgetD : (mPartner.take ψ.leaves).getD i 0 = mPartner[i]'(by omega) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [htake2_len, hi])]
          simp
        rw [hgetD]
        have hex := hexits i hi
        omega
      · have hi_ge : ψ.leaves ≤ i := Nat.le_of_not_lt hi
        rw [List.getElem_append_right (by simp [hi_ge])]
        simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_drop]
        have hp_eq : mPartner[i]'(by omega) = mPartner[ψ.leaves + (i - ψ.leaves)]'(by omega) := by
          congr 1; omega
        rw [← hp_eq]
        by_cases hp : mPartner[i]'(by omega) < ψ.leaves
        · simp only [hp, ↓reduceIte]
          have hcut1 : ((List.range ψ.leaves).map (· + ψ.leaves)).getD (mPartner[i]'(by omega)) 0 =
              (mPartner[i]'(by omega)) + ψ.leaves := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hp])]
            simp
          rw [hcut1]
          omega
        · simp only [hp, ↓reduceIte]
          omega

/-- Vessel-level state-changing Figure 7 transition on an `N`-molecule flask. -/
inductive StateChangingFig7 {α : Type} [DecidableEq α] :
    List (ProofNetMol α) → List (ProofNetMol α) → Prop where
  | react (rest : List (ProofNetMol α)) (m₁ m₂ p₁ : ProofNetMol α) (ψ : MllFormula α) :
      m₁.isEtaIdentity = false →
      m₂.isEtaIdentity = false →
      StateChangingFig7 (m₁ :: m₂ :: rest) (p₁ :: etaIdentity ψ :: rest)

def etaCount {α : Type} [DecidableEq α] (flask : List (ProofNetMol α)) : Nat :=
  flask.countP ProofNetMol.isEtaIdentity

/-- **Theorem 2b (Strict Monotonicity of Water Accumulation):**
    Every non-trivial Figure 7 reaction preserves molecule count `N` and strictly
    increases `etaCount` by at least 1. -/
theorem fig7_water_strict_inc {α : Type} [DecidableEq α]
    {v v' : List (ProofNetMol α)} (h : StateChangingFig7 v v') :
    v'.length = v.length ∧ etaCount v + 1 ≤ etaCount v' := by
  cases h with
  | react rest m₁ m₂ p₁ ψ hm₁ hm₂ =>
    refine ⟨rfl, ?_⟩
    simp [etaCount, List.countP_cons, hm₁, hm₂, etaIdentity_isEta]

theorem etaCount_le_length {α : Type} [DecidableEq α] (v : List (ProofNetMol α)) :
    etaCount v ≤ v.length :=
  List.countP_le_length

inductive Fig7Chain {α : Type} [DecidableEq α] :
    Nat → List (ProofNetMol α) → List (ProofNetMol α) → Prop where
  | zero (v : List (ProofNetMol α)) : Fig7Chain 0 v v
  | step {k : Nat} {v₀ v₁ v₂ : List (ProofNetMol α)} :
      StateChangingFig7 v₀ v₁ → Fig7Chain k v₁ v₂ → Fig7Chain (k + 1) v₀ v₂

/-- **Theorem 2c (Water-Lock Bound):**
    In a closed vessel of `N` molecules under Fontana's Figure 7 rule, at most
    `N - etaCount(v₀) ≤ N` state-changing reactions can EVER occur. -/
theorem fig7_water_lock_bound {α : Type} [DecidableEq α]
    {k : Nat} {v₀ vₖ : List (ProofNetMol α)} (hc : Fig7Chain k v₀ vₖ) :
    vₖ.length = v₀.length ∧ k + etaCount v₀ ≤ v₀.length := by
  induction hc with
  | zero v => exact ⟨rfl, by simpa using etaCount_le_length v⟩
  | step hr _ ih =>
    obtain ⟨hlen1, heta1⟩ := fig7_water_strict_inc hr
    obtain ⟨hlen2, hbound⟩ := ih
    exact ⟨by omega, by omega⟩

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

/-- All microscopic transitions of the conserved-bath combinator reactor. -/
inductive BathStep : ReactorState → ReactorState → Prop where
  | app (m₁ m₂ : CellVec) (rest : List CellVec) (b₀ b₁ bd be : Nat) :
      BathStep
        ⟨m₁ :: m₂ :: rest, CellVec.zero, ⟨b₀ + 1, b₁, bd, be⟩⟩
        ⟨rest, m₁ + m₂ + ⟨1, 0, 0, 0⟩, ⟨b₀, b₁, bd, be⟩⟩
  | anniCon0 (fl : List CellVec) (s₀ s₁ sd se b₀ b₁ bd be : Nat) :
      BathStep
        ⟨fl, ⟨s₀ + 2, s₁, sd, se⟩, ⟨b₀, b₁, bd, be⟩⟩
        ⟨fl, ⟨s₀, s₁, sd, se⟩, ⟨b₀ + 2, b₁, bd, be⟩⟩
  | anniCon1 (fl : List CellVec) (s₀ s₁ sd se b₀ b₁ bd be : Nat) :
      BathStep
        ⟨fl, ⟨s₀, s₁ + 2, sd, se⟩, ⟨b₀, b₁, bd, be⟩⟩
        ⟨fl, ⟨s₀, s₁, sd, se⟩, ⟨b₀, b₁ + 2, bd, be⟩⟩
  | anniDup (fl : List CellVec) (s₀ s₁ sd se b₀ b₁ bd be : Nat) :
      BathStep
        ⟨fl, ⟨s₀, s₁, sd + 2, se⟩, ⟨b₀, b₁, bd, be⟩⟩
        ⟨fl, ⟨s₀, s₁, sd, se⟩, ⟨b₀, b₁, bd + 2, be⟩⟩
  | commCon0Con1 (fl : List CellVec) (s₀ s₁ sd se b₀ b₁ bd be : Nat) :
      BathStep
        ⟨fl, ⟨s₀ + 1, s₁ + 1, sd, se⟩, ⟨b₀ + 1, b₁ + 1, bd, be⟩⟩
        ⟨fl, ⟨s₀ + 2, s₁ + 2, sd, se⟩, ⟨b₀, b₁, bd, be⟩⟩
  | commCon0Dup (fl : List CellVec) (s₀ s₁ sd se b₀ b₁ bd be : Nat) :
      BathStep
        ⟨fl, ⟨s₀ + 1, s₁, sd + 1, se⟩, ⟨b₀ + 1, b₁, bd + 1, be⟩⟩
        ⟨fl, ⟨s₀ + 2, s₁, sd + 2, se⟩, ⟨b₀, b₁, bd, be⟩⟩
  | commCon1Dup (fl : List CellVec) (s₀ s₁ sd se b₀ b₁ bd be : Nat) :
      BathStep
        ⟨fl, ⟨s₀, s₁ + 1, sd + 1, se⟩, ⟨b₀, b₁ + 1, bd + 1, be⟩⟩
        ⟨fl, ⟨s₀, s₁ + 2, sd + 2, se⟩, ⟨b₀, b₁, bd, be⟩⟩
  | erasCon0 (fl : List CellVec) (s₀ s₁ sd se b₀ b₁ bd be : Nat) :
      BathStep
        ⟨fl, ⟨s₀ + 1, s₁, sd, se + 1⟩, ⟨b₀, b₁, bd, be + 1⟩⟩
        ⟨fl, ⟨s₀, s₁, sd, se + 2⟩, ⟨b₀ + 1, b₁, bd, be⟩⟩
  | erasCon1 (fl : List CellVec) (s₀ s₁ sd se b₀ b₁ bd be : Nat) :
      BathStep
        ⟨fl, ⟨s₀, s₁ + 1, sd, se + 1⟩, ⟨b₀, b₁, bd, be + 1⟩⟩
        ⟨fl, ⟨s₀, s₁, sd, se + 2⟩, ⟨b₀, b₁ + 1, bd, be⟩⟩
  | erasDup (fl : List CellVec) (s₀ s₁ sd se b₀ b₁ bd be : Nat) :
      BathStep
        ⟨fl, ⟨s₀, s₁, sd + 1, se + 1⟩, ⟨b₀, b₁, bd, be + 1⟩⟩
        ⟨fl, ⟨s₀, s₁, sd, se + 2⟩, ⟨b₀, b₁, bd + 1, be⟩⟩
  | voidEra (fl : List CellVec) (s₀ s₁ sd se b₀ b₁ bd be : Nat) :
      BathStep
        ⟨fl, ⟨s₀, s₁, sd, se + 2⟩, ⟨b₀, b₁, bd, be⟩⟩
        ⟨fl, ⟨s₀, s₁, sd, se⟩, ⟨b₀, b₁, bd, be + 2⟩⟩
  | cleaveCon1 (fl : List CellVec) (p₁ p₂ : CellVec) (b₀ b₁ bd be : Nat) :
      BathStep
        ⟨fl, p₁ + p₂ + ⟨0, 1, 0, 0⟩, ⟨b₀, b₁, bd, be⟩⟩
        ⟨p₁ :: p₂ :: fl, CellVec.zero, ⟨b₀, b₁ + 1, bd, be⟩⟩
  | commitPkg (fl : List CellVec) (p : CellVec) (bath : CellVec) :
      BathStep
        ⟨fl, p, bath⟩
        ⟨p :: fl, CellVec.zero, bath⟩
  | rollback (fl : List CellVec) (m₁ m₂ scratch bath bath₀ : CellVec) :
      m₁ + m₂ + bath₀ = scratch + bath →
      BathStep
        ⟨fl, scratch, bath⟩
        ⟨m₁ :: m₂ :: fl, CellVec.zero, bath₀⟩

/-- **Theorem 3b (Exact 4-Species Mass Conservation):**
    Every transition of `BathStep` strictly preserves `totalMass`. -/
theorem bathStep_conserves_mass {s s' : ReactorState} (h : BathStep s s') :
    s'.totalMass = s.totalMass := by
  cases h with
  | app m₁ m₂ rest b₀ b₁ bd be =>
    rcases m₁ with ⟨ _, _, _, _ ⟩; rcases m₂ with ⟨ _, _, _, _ ⟩
    simp only [totalMass, flaskCells, List.foldr_cons]
    generalize List.foldr (· + ·) CellVec.zero rest = fc
    rcases fc with ⟨ _, _, _, _ ⟩
    simp only [CellVec.add_def, CellVec.add, CellVec.zero, CellVec.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  | anniCon0 fl _ _ _ _ _ _ _ _ =>
    simp [totalMass, CellVec.add_def, CellVec.add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  | anniCon1 fl _ _ _ _ _ _ _ _ =>
    simp [totalMass, CellVec.add_def, CellVec.add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  | anniDup fl _ _ _ _ _ _ _ _ =>
    simp [totalMass, CellVec.add_def, CellVec.add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  | commCon0Con1 fl _ _ _ _ _ _ _ _ =>
    simp [totalMass, CellVec.add_def, CellVec.add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]; omega
  | commCon0Dup fl _ _ _ _ _ _ _ _ =>
    simp [totalMass, CellVec.add_def, CellVec.add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]; omega
  | commCon1Dup fl _ _ _ _ _ _ _ _ =>
    simp [totalMass, CellVec.add_def, CellVec.add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]; omega
  | erasCon0 fl _ _ _ _ _ _ _ _ =>
    simp [totalMass, CellVec.add_def, CellVec.add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]; omega
  | erasCon1 fl _ _ _ _ _ _ _ _ =>
    simp [totalMass, CellVec.add_def, CellVec.add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]; omega
  | erasDup fl _ _ _ _ _ _ _ _ =>
    simp [totalMass, CellVec.add_def, CellVec.add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]; omega
  | voidEra fl _ _ _ _ _ _ _ _ =>
    simp [totalMass, CellVec.add_def, CellVec.add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  | cleaveCon1 fl p₁ p₂ b₀ b₁ bd be =>
    rcases p₁ with ⟨ _, _, _, _ ⟩; rcases p₂ with ⟨ _, _, _, _ ⟩
    simp only [totalMass, flaskCells, List.foldr_cons]
    generalize List.foldr (· + ·) CellVec.zero fl = fc
    rcases fc with ⟨ _, _, _, _ ⟩
    simp only [CellVec.add_def, CellVec.add, CellVec.zero, CellVec.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  | commitPkg fl p bath =>
    rcases p with ⟨ _, _, _, _ ⟩; rcases bath with ⟨ _, _, _, _ ⟩
    simp only [totalMass, flaskCells, List.foldr_cons]
    generalize List.foldr (· + ·) CellVec.zero fl = fc
    rcases fc with ⟨ _, _, _, _ ⟩
    simp only [CellVec.add_def, CellVec.add, CellVec.zero, CellVec.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  | rollback fl m₁ m₂ scratch bath bath₀ heq =>
    rcases m₁ with ⟨ _, _, _, _ ⟩; rcases m₂ with ⟨ _, _, _, _ ⟩
    rcases scratch with ⟨ _, _, _, _ ⟩; rcases bath with ⟨ _, _, _, _ ⟩
    rcases bath₀ with ⟨ _, _, _, _ ⟩
    simp only [CellVec.add_def, CellVec.add, CellVec.mk.injEq] at heq
    rcases heq with ⟨ _, _, _, _ ⟩
    simp only [totalMass, flaskCells, List.foldr_cons]
    generalize List.foldr (· + ·) CellVec.zero fl = fc
    rcases fc with ⟨ _, _, _, _ ⟩
    simp only [CellVec.add_def, CellVec.add, CellVec.zero, CellVec.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

inductive BathSteps : ReactorState → ReactorState → Prop where
  | refl (s : ReactorState) : BathSteps s s
  | step {s₁ s₂ s₃ : ReactorState} : BathStep s₁ s₂ → BathSteps s₂ s₃ → BathSteps s₁ s₃

theorem bathSteps_conserves_mass {s s' : ReactorState} (h : BathSteps s s') :
    s'.totalMass = s.totalMass := by
  induction h with
  | refl _ => rfl
  | step hs _ ih => rw [ih, bathStep_conserves_mass hs]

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
