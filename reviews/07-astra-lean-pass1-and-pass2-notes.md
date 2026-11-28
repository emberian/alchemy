# GPT-6.2 Astra Engineering Notes: Pass 1 & Pass 2 of `lean/Alchemy/Conservation.lean`

*Archived from **GPT-6.2 Astra**'s Pass 1 and Pass 2 runs on [`lean/Alchemy/Conservation.lean`](../lean/Alchemy/Conservation.lean), bracketing **Kimi**'s adversarial statement audit ([`reviews/05-kimi-lean-statement-audit.md`](05-kimi-lean-statement-audit.md)).*

---

## Pass 1 Summary & Five-Mutation Compilation Gate

Replaced `MacroReactionA`, `StateChangingFig7`, and `BathStep` in [`lean/Alchemy/Conservation.lean`](../lean/Alchemy/Conservation.lean). Lean 4.36.0 checked the complete file with exit code 0, zero warnings, no Mathlib, no `sorry`, and no declared axioms.

| Result | What Lean proves |
|---|---|
| **Rule A** | An external-head cut removes exactly `ℓ` identity links and `ℓ − 1` gates of each kind (`ruleA_primary_decay`). Closed elementary reduction traces satisfy both the structural-size and open-conclusion extinction bounds (`closed_ruleA_bound`). |
| **Figure 7** | Both splice products are well formed. The signed literal multiset, identity links, tensor gates, and par gates are conserved (`fig7_conservation`). Either `η` reactant leaves the vessel unchanged up to conclusion rotation and vessel permutation (`fig7_eta_left_noop`, `fig7_eta_right_noop`). Every state-changing firing therefore consumes two non-water reactants, and at most `v₀.length − countEta v₀` such firings can occur (`fig7_water_lock_bound`). |
| **Hydrolysis & equilibrium** | Given the conclusion split and ordered crossing endpoints, executable hydrolysis reconstructs both reactants (`fig7_hydrolysis_roundtrip`). Every one-water channel satisfies `weight(V) · p = weight(V′) · q` (`exact_pairwise_detailed_balance`). Around every closed reversible path, the forward and reverse rate products agree (`closed_cycle_rates`). |
| **Port arena** | Executable `ANNI`, `ERAS`, `VOID`, and `COMM` preserve reciprocal, fixed-point-free wiring on live ports and all four components of `liveCellCounts + bath` (`concrete_step_conservation`). Concrete executions check the `COMM` square, `ANNI` neighbor pairing, and internal auxiliary wires. |

**Rate-law subtlety uncovered during formalization:** Two non-identity reactants can produce *two* waters (`ΔN_η = +2`) when their transposed matchings cancel (`two_water_example`), requiring `(p², q²)` on gain-two channels and `(1, 1)` on identity exchanges.

**Intentional rule-mutation verification (all five failed Lean compilation as intended):**

| Intentional rule mutation | Theorem that rejected the mutation |
|---|---|
| Remove the splice's opposite-forest offset | `primary_left`, `fig7_esterification_exact` |
| Take the local endpoint during hydrolysis | `fig7_hydrolysis_roundtrip` |
| Reuse a `COMM` square pin | `pin_account`, `comm_square_exact` |
| Omit one `COMM` bath debit | `cells_account`, `comm_execution` |
| Cross `ANNI`'s two neighbor pairs | `anni_boundary_exact` |

---

## Pass 2 Summary (Closing All Four Gaps from `reviews/05`)

Closed all four specification and guard gaps identified in Kimi's blind statement audit:

1. **Raw splice soundness (`fig7SpliceHead_sound`):** Added `WellFormed` checks directly into `fig7SpliceHead`, proving that successful execution on arbitrary raw tables certifies both inputs, both outputs, and the exact water species with zero external `Site` premises.
2. **Independent geometric hydrolysis (`GeometricCut` / `fig7Hydrolyze_iff_splice`):** Removed `fig7SpliceHead` from `fig7Hydrolyze`'s guard completely. The reverse guard checks only that ordered, literal-matched tips cover every crossing wire (`GeometricCut`); right-endpoint uniqueness follows from involution, and the 140-line constructive proof `splice_of_geometricCut` establishes both directions of `fig7Hydrolyze_iff_splice` plus uniqueness of `ends = tips f.leaves a`.
3. **Aggregate channel balance & constant-rate obstruction (`aggregate_detailed_balance`, `no_constant_rates_for_changed_events`):** Defined `HydroEvent` independently of `Fig7Event`, proved mutually inverse channel maps (`toHydro_toFig7`, `toFig7_toHydro`), proved aggregate detailed balance over arbitrary finite paired channel lists (including multiplicity and reordering), and proved that the gain-two collision rules out constant positive unequal rates `(p ≠ q)` over every inhabited atom alphabet.
4. **Proof structures vs. Danos–Regnier proof nets (`checkDanosRegnier`):** Documented `WellFormed` explicitly as a signed involutive axiom matching (cut-free proof structure) and added an executable `2^parGates` switching verifier accepting all four Figure 7 nets (`fig7_danosRegnier`) while rejecting cyclic (`cyclic_proof_structure`) and disconnected-switching (`mixed_switching_proof_structure`) structures by `decide`.
