# HORSESHIT.md — Candid Self-Audit of What Is Real vs. What Still Smells

A repository about proofs that run and chemistry with conservation laws has no business laundering shortcuts as "future work." Here is an exact separation of what is load-bearing today versus what is still simplified, hand-coded, or unbridged.

---

## 1. The Cubical Normaliser (`src/cubical.rs`)

### What is real
- **`DimArena` (free De Morgan ROBDDs)** and **`CofArena` (downward-closed ternary face TDDs)** are genuine, canonical, arbitrary-dimension decision diagrams. They decide exact free De Morgan interval equality (refuting both Boolean collapse $i \land \sim i = 0$ and Kleene's false inequality $i \land \sim i \le j \lor \sim j$), compile De Morgan connection pullbacks $E_0(r), E_1(r)$ without corner enumeration, and implement the exact left-adjoint existential support projection $\exists_{v \notin \mathrm{supp}}\,\chi$.
- **`CubicalEngine::reindex`** genuinely deduplicates both permutation-reordered face walks ($2^4 \cdot 4! = 384 \to 16$ corner answers) and `gum`-style cross-wall `hcomp` bodies under disjoint outer guards (`i_1 = 0` vs. `i_1 = 1`).

### What is still horseshit
1. **`β₃ = -2` is Ljungström–Mörtberg's 2022/2023 simplified term, NOT Brunerie's unmodified 2016 12-arrow term.**
   - `eval_signed_brunerie_beta3` builds and reduces the 3-cube $(i, j, k) \mapsto \eta_3(\ell(\mathrm{loop}\,i, \mathrm{loop}\,j)(k)) : \Omega^3 S^3$ to `-2`. That term already normalises in $< 4\text{ s}$ in Cubical Agda (`DirectProof.agda`) and $< 0.5\text{ ms}$ in Kovács's `cctt` with `ghcom`.
   - The actual 2016 bottleneck — arrow $f_5 = h$ (`fibContrHopfThree(test0To4)` in `brunerie3.ctt`, which OOMs 8 GB RAM in 4 of 6 axis orders) — is **not yet expressed or run here**.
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
1. **Vector accounting vs. port-graph refinement.**
   - `BathStep` steps `(List CellVec × CellVec × CellVec)` **4-integer cell-count vectors**, not port-wired `ScratchArena` graphs! Two `Con0` cells in scratch suffice for `BathStep.anniCon0` even if their principal ports aren't connected. Unlike `Obend/Hardware/Hvm/Inet.lean` (`inetOfHvm_sound`), we have **not** yet proved in Lean that `ScratchArena::collide_packages` refines `BathSteps` or preserves wire involutivity.
2. **Abstract vessel relations in Theorems 1c & 2c.**
   - `MacroReactionA` and `StateChangingFig7` prove the $\le S_0$ extinction bound and the $\le N - N_\eta(0)$ water-lock bound over abstract counter/multiset relations rather than deriving those transitions from Danos–Regnier-verified `ProofNet` graph cuts modulo sequent conclusion permutation (which `src/mll.rs` and `src/flask.rs` *do* implement in Rust, and where forgetting sequent exchange initially broke the `<= N` test before `ProofNet::canonicalize` fixed it!).
3. **Final ledger vs. schedule-reachable ledger.**
   - `template_duplication_stoichiometry` equates initial and final 4-masses without exhibiting the `BathSteps` trace or bounding peak $\delta$ working capital (which depends on `COMM` tie-breaking in `spend_q`, as witnessed by `Package::schedule_witness_m5()`).

---

## 3. The Conserved-Bath Reactor (`src/inet.rs`, `src/flask.rs`)

### What is real
- `Package::guarded_polymerase` + `decoder_for_dups` (`{P_copy, D_1, !P_copy, !D_1}`) genuinely satisfies $S \circ S = S$ under `commute_con0_con1 = false` and repairs $100\%$ polymerase deletion from the bath.
- `Package::replicator_m(m)` ($m \ge 2$, $8m + 5$ cells) genuinely exhibits the predicted $m = 5$ survival phase transition ($e^*/r^* = \frac{2}{m-2}$) across $2 \times 10^6$ random mass-action collisions in a closed finite bath with zero chemostat.

### What is still horseshit
1. **Seeded replicators vs. *de novo* abiogenesis from a random small-molecule soup.**
   - Both `{P_copy, D_1, !P_copy, !D_1}` ($7$–$13$ cells) and `{R_45, E}` ($45$ and $1$ cells) survive **once seeded**.
   - Starting from an uncompartmentalized random soup of 1–3 cell species (`alchemy soup`), bare 1-cell erasers $E = \epsilon$ act as a "universal acid" ($E + X \to E$) and digest rare multi-cell catalysts down to `1 x E` in a few hundred collisions; conversely, setting $B_\epsilon = 0$ without compartments or reversible hydrolysis causes `2 -> 1` polymer lockup.
   - Solving *de novo* emergence requires either **(a) spatial vesicles / capability-bounded compartments** (coupled finite-bath cells on a graph) or **(b) rank-1 polymorphic MELL port types** preventing bare erasers from eating non-weakenable linear operators.
2. **`src/mll.rs` and `src/inet.rs` are not yet bridged by a rank-1 MELL type-checker / compiler.**
   - `mll.rs` runs multiplicative proof-nets ($\mathrm{MLL}^-$ / $\mathrm{MLL}_{\mathrm{MIX}}$) and `inet.rs` runs untyped 4-symbol interaction combinators, while the rank-1 polymorphic $\mathrm{MELL}$ unification layer ($O(n)$ Paterson–Wegman shared-DAG unification on port schemes, e.g. $\{H, K, I, !H, !K\}$) lives only in `notes/02-conserved-bath-organisations.md` §3 so far.
3. **Data-structure micro-costs left on the table:**
   - `std::collections::HashMap` (SipHash-1-3) is used everywhere instead of `FxHashMap` (`rustc-hash`).
   - `ProofNet::verify_danos_regnier` enumerates $2^{\#\parr}$ switchings (capped at $24$ $\parr$-gates) instead of linear-time Danos–Regnier contractibility (Guerrini 1999 / Murawski–Ong 2006).
   - `ScratchArena::can_cleave_con1` allocates a `vec![false; kinds.len()]` per root `Con1` check instead of using a reusable epoch-stamped `Vec<u32>` buffer on `ScratchArena`.
