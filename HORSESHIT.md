# HORSESHIT.md — Candid Self-Audit of What Is Real vs. What Still Smells

A repository about proofs that run and chemistry with conservation laws has no business laundering shortcuts as "future work." Here is an exact separation of what is load-bearing today versus what is still simplified, hand-coded, or unbridged.

---

## 1. The Cubical Normaliser (`src/cubical.rs`)

### What is real
- **`DimArena` (free De Morgan ROBDDs)** and **`CofArena` (downward-closed ternary face TDDs)** are genuine, canonical, arbitrary-dimension decision diagrams. They decide exact free De Morgan interval equality (refuting both Boolean collapse $i \land \sim i = 0$ and Kleene's false inequality $i \land \sim i \le j \lor \sim j$), compile De Morgan connection pullbacks $E_0(r), E_1(r)$ without corner enumeration, and implement the exact left-adjoint existential support projection $\exists_{v \notin \mathrm{supp}}\,\chi$.
- **`CubicalEngine::reindex`** genuinely deduplicates both permutation-reordered face walks ($2^4 \cdot 4! = 384 \to 16$ corner answers) and `gum`-style cross-wall `hcomp` bodies under disjoint outer guards (`i_1 = 0` vs. `i_1 = 1`).

### What is still horseshit
1. **`β₃ = -2` is Ljungström–Mörtberg's 2022/2023 simplified term, NOT Brunerie's unmodified 2016 12-arrow term, and `degree_s3` is a hand-coded degree counter.**
   - `eval_signed_brunerie_beta3` builds the 3-cube $(i, j, k) \mapsto \eta_3(\ell(\mathrm{loop}\,i, \mathrm{loop}\,j)(k)) : \Omega^3 S^3$ and extracts `-2` via `degree_s3`, which directly sums signed `SuspMerid(3, z, r)` crossings and `HComp` boundary-wall contributions (NOT general `Glue`/type-family Kan transport). Moreover, $\beta_3$ already normalises in seconds in Cubical Agda (`DirectProof.agda`) and sub-millisecond in Kovács's `cctt` with `ghcom`.
   - The `384 -> 16` corner walk only confirms hash-consed equality of the $16$ cube vertices, not sharing inside a real bottleneck computation.
   - The actual 2016 bottleneck — arrow $f_5 = h$ (`fibContrHopfThree(test0To4)` in `mortberg/cubicaltt`'s `brunerie3.ctt`, which OOMs 8 GB RAM in 4 of 6 axis orders) — should be tested directly inside forked **`cubicaltt`** (or **`cctt`**) with `(Term, DimSub, Cof)` memoisation rather than re-inventing a `.ctt` front-end in Rust.
2. **No general open cubical $\lambda/\Pi/\Sigma/\mathrm{PathP}/\mathrm{Glue}/\mathrm{Type}$ evaluator yet.**
   - `ValNode` currently covers ground `Int`, `S¹`, `Susp` ($S^2, S^3$), `S¹ ∗ S¹`, and formal `HComp` boxes.
   - Instead of evaluating a general cubical core language with `Glue` / `ua`, `transGlue`, universe levels, higher-truncation `hub`/`spoke` constructors, and compiled dependent HIT case trees, `src/cubical.rs` implements the specific maps `cup_s1_s1`, `apply_eta3`, `winding_s1`, `transport_hopf_s2`, and `degree_s3` directly as memoised Rust methods.
   - In particular, `s1_mul` only implements unit laws, `HComp` distribution, and same-axis loop composition (`degree_s2_surface` transports `base : S¹`, so multi-axis `rotLoop` is never reached; hitting multi-axis `s1_mul` explicitly panics via `unimplemented!` rather than silently returning a wrong term).
   - **Gate to clear this:** Parse and evaluate `brunerie3.ctt` (specifically `Glue`, `transGlue`, `PathP`, $\Pi$, $\Sigma$, and user-defined HIT eliminators) and run `fibContrHopfThree(test0To4)` across all six axis orders `ijk, ikj, jik, jki, kij, kji` while logging `(box_id, canon_dim_sub, projected_locus)` hit rates.

---

## 2. The Lean 4 Proofs (`lean/Alchemy/Conservation.lean`)

### What is real
- Zero `sorry`, zero external axioms, compiles standalone in `< 2 s` under Lean 4.36.0.
- Exact verification of Fontana's Figure 7 reaction (`fig7_esterification_exact`), left $\eta$-identity absorption (`fig7_eta_left_noop`), the Port-Cell Identity (`port_cell_identity`), 4-vector `BathStep` invariance (`bathStep_conserves_mass`), and net `Δ + M -> 2 M` stoichiometry (`template_duplication_stoichiometry`).

### What is still horseshit
1. **Near-tautological macro relations (`MacroReactionA`, `StateChangingFig7`, `BathStep`) that bake the conclusion into the constructor.**
   - In Wave 1's `Conservation.lean`, `MacroReactionA` assumes as hypotheses that `axLinks`, `tensorGates`, and `parGates` drop by the cut formula's counts and then proves their sum drops; `StateChangingFig7` allows *any* primary product `p1`, appends `etaIdentity psi` by definition, and proves the $\eta$-count increases without ever calling `fig7SpliceHead`; `BathStep` encodes the 4-vector addition table directly in its constructors; and `port_cell_identity` is `omega` subtracting its two linear hypotheses. Mutating the actual graph-rewriting rules would not make those macro theorems fail!
   - A real Lean formalization must state and prove Theorem 2 (and its reversible hydrolysis equilibrium extension) **directly over `fig7SpliceHead`**, and state mass/involution conservation **over explicit port-wired graphs**.
3. **Final ledger vs. schedule-reachable ledger.**
   - `template_duplication_stoichiometry` equates initial and final 4-masses without exhibiting the `BathSteps` trace or bounding peak $\delta$ working capital (which depends on `COMM` tie-breaking in `spend_q`, as witnessed by `Package::schedule_witness_m5()`).

---

## 3. The Conserved-Bath Reactor (`src/inet.rs`, `src/flask.rs`)

### What is real
- `Package::guarded_polymerase` + `decoder_for_dups` (`{P_copy, D_1, !P_copy, !D_1}`) genuinely satisfies $S \circ S = S$ under `commute_con0_con1 = false` and repairs $100\%$ polymerase deletion from the bath.
- `Package::replicator_m(m)` ($m \ge 2$, $8m + 5$ cells) genuinely exhibits the predicted $m = 5$ survival phase transition ($e^*/r^* = \frac{2}{m-2}$) across $2 \times 10^6$ random mass-action collisions in a closed finite bath with zero chemostat.

### What is still horseshit
1. **No *de novo* unseeded soup or RAF census has been run yet, and closed-box turnover violates detailed balance.**
   - Both `{P_copy, D_1, !P_copy, !D_1}` ($7$–$13$ cells) and `{R_45, E}` ($45$ and $1$ cells) were **designed and seeded by hand** (building on GPT-6.2 Astra's 29-cell replicator $R_{29}$).
   - `cmd_soup` (`src/main.rs`) did **not** run an unseeded random 1–3 cell soup: it seeded a hand-picked 7-species mixture (`R29, E, I, K, Δ, !Δ, D1`) with 30 copies of `E`, which digested the other seeded species down to `1 x E` under Lafont's `ERAS` rule. What an unseeded 1–5 cell chemistry actually contains (`maxRAF` / `irrRAF` autocatalytic sets) has **not** yet been computed.
   - Furthermore, `{R_45, E}` turns over for $2 \times 10^6$ collisions in a closed vessel only because every rule is **irreversible** ($k_- = 0$, no free energy or detailed balance) — a perpetual-motion cycle rather than genuine thermodynamic homeostasis driven by a chemical potential $\Delta \mu > 0$.
   - Finally, carrying AlChemy's "collide two normal forms, run to normal form or roll back" transaction model into interaction nets creates artificial failure modes (`T_max`, `BathExhausted` rollback, vicious-circle aborts) that vanish in a whole-soup port graph with reversible local interactions.
2. **`src/mll.rs` and `src/inet.rs` are not yet bridged by a rank-1 MELL type-checker / compiler.**
   - `mll.rs` runs multiplicative proof-nets ($\mathrm{MLL}^-$ / $\mathrm{MLL}_{\mathrm{MIX}}$) and `inet.rs` runs untyped 4-symbol interaction combinators, while the rank-1 polymorphic $\mathrm{MELL}$ unification layer ($O(n)$ Paterson–Wegman shared-DAG unification on port schemes, e.g. $\{H, K, I, !H, !K\}$) lives only in `notes/02-conserved-bath-organisations.md` §3 so far.
3. **Data-structure micro-costs left on the table:**
   - `std::collections::HashMap` (SipHash-1-3) is used everywhere instead of `FxHashMap` (`rustc-hash`).
   - `ProofNet::verify_danos_regnier` enumerates $2^{\#\parr}$ switchings (capped at $24$ $\parr$-gates) instead of linear-time Danos–Regnier contractibility (Guerrini 1999 / Murawski–Ong 2006).
   - `ScratchArena::can_cleave_con1` allocates a `vec![false; kinds.len()]` per root `Con1` check instead of using a reusable epoch-stamped `Vec<u32>` buffer on `ScratchArena`.
