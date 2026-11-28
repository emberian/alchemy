# Adversarial Audit of `lean/Alchemy/Conservation.lean` (Pass 1)

*Blind adversarial proof-statement audit written by **Kimi** (`kimi 2.5.3`) against Pass 1 of [`lean/Alchemy/Conservation.lean`](../lean/Alchemy/Conservation.lean) (`astra/lean-reversible` commit `21af136`) before Pass 2 tightening.*

---

## Verdict

I found no apparent logical inconsistency in the Lean statements. The strongest results are genuine graph-matching and accounting theorems. The chemical interpretations are nevertheless substantially stronger than the formal content:

1. `ProofNetMol.WellFormed` is only a signed perfect matching, not MLL proof-net correctness.
2. Successful raw `fig7SpliceHead` execution has no generic soundness theorem unless well-formedness is supplied separately.
3. Hydrolysis soundness is largely a projection of an exact forward-reexecution guard.
4. `ReversibleFig7.balance` is per constructed channel, with rates defined to make balance hold; it is not an aggregate CTMC detailed-balance theorem.
5. Rule A and the port arena prove invariants of inductively defined transitions, not that those transitions are the unique or physically correct chemistry.

Severity below concerns the advertised interpretation, not Lean kernel soundness.

## High-impact gaps and tautologies

### HIGH — `WellFormed` does not justify the name `ProofNetMol`

`Conservation.lean:390-395` requires exactly:

- one partner entry per literal position;
- boundedness, involution, and no fixed point;
- complementary atom and polarity at paired positions.

It imposes **no connectedness, acyclicity, Danos–Regnier switching condition, or other MLL correctness criterion**. Thus these are proof structures, not necessarily proof nets. For example, conclusions

```lean
[tensor (pos A) (pos B), tensor (neg A) (neg B)]
```

with `partner = [2,3,0,1]` satisfy the signed involution, although the two formula trees joined by two cross-edges contain a cycle and are not an MLL proof net. Disconnected matchings over four separate conclusions are accepted too.

Consequently, `primary_wellFormed`, `fig7_conservation`, and `rotate_wellFormed` prove preservation of a perfect matching, **not preservation of provability or proof-net correctness**.

The edge cases that are handled correctly are:

- duplicate literals: positions, rather than atom values, are matched; `two_water_example` exercises this;
- self-loops: forbidden by `mate i ≠ i` (and independently by polarity);
- conclusion ordering: explicitly represented; rotation carries the matching and is proved inverse and well-formedness preserving.

### HIGH — raw `fig7SpliceHead` success is not generally sound

The executable guard at `Conservation.lean:429-438` checks head formulas, partner-table lengths, and head exits, but not either input's `WellFormed`. On arbitrary raw inputs it can succeed and produce a malformed matching.

All general soundness results repair this by assumptions:

- `primary_wellFormed` takes two `Site` witnesses, each containing `WellFormed` (`:496-500`, `:569-570`).
- `fig7_conservation` and `ruleA_primary_decay` likewise take `Site`s.
- `sites_of_splice` and `ester_iff_hydrolysis` explicitly add `a.WellFormed` and `b.WellFormed` (`:1273-1298`).

There is no theorem of the form “if `fig7SpliceHead f a b = some (p,w)` on arbitrary `a,b`, then the outputs are valid.” The exact Figure 7 example is sound by computation, but does not close this generic gap.

### HIGH — detailed balance is constructed per channel, not established for a CTMC

At `Conservation.lean:1323-1329`, the forward and reverse rates are **defined** as powers of `p` and `q` determined by the water-count difference. `ReversibleFig7.balance` (`:1337-1345`) is therefore the intended algebraic identity, not independent evidence that a chemical rate model satisfies detailed balance. The `run` premise of `hydro` is redundant: `Fig7Event.reverse` proves it for every event, so it does not further restrict chemistry.

Missing from a genuine CTMC claim are:

- a state space and generator;
- aggregation of rates over all channels connecting the same pair of states;
- finiteness/summability of those channels;
- a theorem equating aggregate forward and reverse multiplicities via channel reversal;
- kinetic prefactors or independent empirical rates.

Per-channel balance could be summed if reversal gives a finite multiplicity-preserving bijection, but that aggregation theorem is absent. `exact_pairwise_detailed_balance` (`:1347-1354`) concerns one supplied event with an assumed gain of exactly one. `closed_cycle_rates` (`:1372-1380`) is sound cancellation for products along the constructed relation, not a theorem about an independently defined stochastic process.

`two_water_example` formally establishes a concrete gain-two transition and its hydrolysis. Its docstring's “forbids” is an informal corollary using the balance theorem; the example's own type does not state a general prohibition.

### MEDIUM — hydrolysis soundness and half of the equivalence are definitional

`fig7Hydrolyze` constructs candidate reactants and accepts them only if they are well-formed **and exact reapplication of `fig7SpliceHead` returns the original `(p,w)`** (`:1150-1156`). Therefore:

- `hydrolysis_sound` merely extracts this guard (`:1253-1261`);
- the reverse direction of `ester_iff_hydrolysis` is the same guard projection;
- hydrolysis cannot certify an alternative inverse chemistry independently of the chosen forward implementation.

This is not an unsoundness bug: it is a strong, safe recognizer. The nontrivial result is `fig7_hydrolysis_roundtrip` (`:1213-1251`), which shows that the canonical `tips` reconstruct every valid forward site. The equivalence is best read as **completeness of a recognizer for exact forward reachability**, not an independent chemical characterization.

### MEDIUM — Rule A is an abstract arithmetic transition system

`MllVessel` (`:125-133`) stores unconstrained lists and counters; there is no invariant tying cuts, conclusions, and gate counts to an actual MLL derivation. `StepA` is the definition of the permitted chemistry, so `stepA_conserves_invariants` proves invariance under that definition, not under independently specified orthodox MLL reduction.

`stepA_work`, `ReductionTrace.work`, and `closed_ruleA_bound` (`:266-323`) are real arithmetic trace results. However:

- closure of initial and final cut lists is assumed;
- no normalization or termination theorem is proved;
- `closed_ruleA_bound` bounds only completed represented traces;
- there is no theorem named `ruleA_trace_decay` in this file; the relevant results are the three above.

`ruleA_primary_decay` (`:869-894`) is a sound size calculation for the Figure 7 primary after discarding detached water. It has no formal connection to `StepA` or `ReductionTrace`, despite the Rule A name.

## Rock-solid results, relative to their actual definitions

### Formula and Rule A arithmetic

`dual_involutive`, `dual_ne_self`, leaf/gate counts, and polarity/count dualities (`:13-119`) are direct structural facts with no evident gap.

`stepA_conserves_invariants` is valid for every `StepA` constructor. The net-charge argument uses removal of a genuine dual pair; gate asymmetry is preserved because both annihilation constructors decrement tensor and par counts together.

The trace measure and closed-trace bounds follow from actual constructor steps and accumulated `initiated` labels. Nat subtraction in `3*leaves-2` is protected by `leaves_pos`. These are good theorems about the represented traces.

### Canonical Figure 7 splicing

Under `Site` assumptions, `primary_wellFormed` is substantive: it proves boundedness, involution, absence of fixed points, and polarity for the rewired matching. `splice_forest`, `fig7_conservation`, and `ruleA_primary_decay` correctly derive multiset and additive-count conservation from the head decomposition.

`fig7_eta_left_noop` is an exact left identity. `fig7_eta_right_noop` is **not a literal right identity**: it returns `rotate [f] g a` (`:755-758`). This is later correctly treated up to `VesselEquiv`; the name should not be read as definitional equality to `a`.

`VesselEquiv.statistics`, `Fig7Event.nonwater`, `water_gain`, and `fig7_water_lock_bound` are coherent consequences of exact eta recognition and equivalence-invariant counts. The water-lock bound counts only non-equivalent forward steps (`Fig7Chain.fire`). Arbitrarily many idle identity collisions are allowed, and no termination or bound on total firings is claimed or proved.

### Arena validity and mass accounting

`ArenaData.Valid` (`:1723-1725`) is stronger than a loose edge-list interpretation: unique slot keys plus endpoint coverage imply each live pin has exactly one incident end, exclude self-loops and duplicate incidence, and support the involution theorem. Out-of-range `wire` defaults to itself only for non-live addresses.

`Edit.account` and `applyEdits_account` accurately account for port-end incidence, including closed-wire splicing. `Fires.preserves` genuinely proves both validity and mass preservation from local slot/edit accounting and bath funding. `fire?_sound` and `concrete_step_conservation` correctly lift this through the executable API. The exact ANNI/COMM/internal-path examples are useful connectivity regressions beyond scalar conservation.

`port_cell_identity` and `template_duplication_stoichiometry` are also sound arithmetic under their stated wiring and budget hypotheses; they do not independently establish those hypotheses for a generated net.

## Mutation analysis: what the main statements cannot see

These are statement-level adversarial mutations, not claims that the existing proofs are broken.

- **Rule A:** changing `axLoop` to consume `ax + 42` instead of `ax + 2` preserves charge and gate asymmetry and only strengthens the work inequalities. The Rule A conservation/decay statements can still hold although the rewrite is physically wrong. Likewise, tensor/par decomposition has almost identical arithmetic, so these theorems do not authenticate the intended reduction semantics.
- **Figure 7:** behavior on non-well-formed raw inputs is essentially unconstrained by the main theorems. More generally, any alternative rewiring that still produces a signed perfect matching on `g ++ d` satisfies the *forms* of matching and additive-conservation claims. Hydrolysis reuses the same splice and cannot detect a jointly wrong convention. The exact Figure 7 example and eta no-ops constrain only selected cases; they do not prove uniqueness of the canonical chemistry.
- **Reversible rates:** for gain zero or gain two, multiplying both directions' rates by a common channel-dependent factor leaves `balance`, `reverse`, path balance, and closed-cycle rates intact. The generic statements do not determine absolute rates or aggregate multiplicities. The gain-one exact theorem fixes only its selected case.
- **Port arena:** swapping the two ANNI auxiliary splices preserves all port-end counts, validity, and mass, so `Fires.preserves` and `concrete_step_conservation` remain true despite different connectivity. Here `anni_boundary_exact` is specifically valuable and would catch that mutation. Similar permutations of COMM's four new links pass generic accounting but are caught by `comm_square_exact`. Adding an unnecessary borrow and equal refund is invisible to mass conservation wherever funding succeeds.

Thus scalar conservation is necessary but radically insufficient for chemical correctness. The connectivity regressions and canonical roundtrip narrow the gap, but only for tested cases or the implementation's own fixed point.

## Bottom line

- **Rock solid:** signed-involution preservation for valid sites; canonical hydrolysis roundtrip; eta/count bounds; per-constructed-channel balance algebra; port validity and mass accounting; exact computational examples.
- **Honest modeling scope:** cut-free proof structures without correctness criteria; exact eta molecules as “water”; selected channels with natural-number weights; state-changing rather than total step counts; finite conserved cell accounting.
- **Genuine presentation/specification gaps:** any reading of `WellFormed` as full proof-net correctness, raw splice success as generic soundness, hydrolysis as an independent inverse validator, or `ReversibleFig7.balance` as aggregate CTMC detailed balance.
- **Tautological wrappers:** `hydrolysis_sound`, the reverse direction of `ester_iff_hydrolysis`, and much of `ReversibleFig7.balance` are intentionally close to their defining guards/rate assignments. Their presence should not be counted as independent chemical validation.
