# HORSESHIT.md — Candid Self-Audit of What Is Real vs. What Still Smells

A repository about proofs that run and chemistry with conservation laws has no business laundering shortcuts as "future work." Wave 2 closed the largest Wave 1 gaps identified by our self-audit and external review — and exposed deeper, sharper boundaries that still remain open. Here is the exact ledger.

---

## 1. Cubical Normalisation (`src/cubical.rs` & `experiments/cubicaltt-sharing/`)

### What is real now
- **`DimArena` (free De Morgan ROBDDs)** and **`CofArena` (downward-closed ternary face TDDs)** in [`src/cubical.rs`](src/cubical.rs) decide exact free De Morgan interval equality, connection pullbacks, and existential support projection $\exists_{v \notin \mathrm{supp}}\,\chi$ without vertex enumeration.
- **Direct test on real `mortberg/cubicaltt` (`pi4s3_nobug`, `6f4b9609` and `3005ef40`):** In [`notes/07-cubicaltt-fibcontr-experiment.md`](notes/07-cubicaltt-fibcontr-experiment.md) and [`experiments/cubicaltt-sharing/`](experiments/cubicaltt-sharing/), we forked Mörtberg's Haskell evaluator, reproduced his exact historical `VHComp` counts (`545,101` for `ikj`, `438,692` for `jki`), and measured the normal forms of `fibContrHopfThree(test0To4)`:
  - Upstream GHC achieves **zero** heap sharing (`heap_vhcomp == tree_vhcomp == 550,308` on `ikj`), whereas α-equivalent DAG quotienting collapses `VHComp` nodes by **$149.7\times$ (`550,308 -> 3,676`)** on `ikj` and **$124.3\times$ (`443,899 -> 3,570`)** on `jki`.
  - Trimmed-`Env` (`41%` hits), `normal` (`59%` hits), `face` (`18%` hits), and 64-bit `supportSkip` (`71%` skips) memoisation preserves byte-identical normal forms (`nf_sha256`), cuts 180s RSS roughly in half (`~2.15 GiB -> ~0.83–1.09 GiB`), and reduces live heap `VHComp` allocations by `31%–37%`.

### What still smells / remains open
0. **Wave three: `ijk` and `jik` still do not finish, and the stated remedy was wrong.** Unpatched upstream finishes `kij` and `kji` on a quiet box; `ijk` and `jik` are killed at 8 GB and at 20 GB. Keys up to renaming make `hcomp` and `transGlue` hit, but most intermediate Kan problems are distinct even up to renaming of every name (124,399 against 3,676 classes in the result on `ikj`), so item 1's conclusion below ("values must be α-canonically hash-consed") does not by itself rescue the computation. The memoising evaluator is slower than upstream and unverified ([`RESULTS.md`](experiments/cubicaltt-sharing/canon/RESULTS.md)).
1. **Bolt-on `StableName` memoisation in `cubicaltt` recorded `0` hits on `hcomp` and `transGlue`, and did not finish `ijk` or `jik` (its `kij`/`kji` timeouts were box load).**
   - Across `641,569` `hcomp` and `2,618` `transGlue` calls on `ikj`, `cubicaltt-dag` got literally **zero** cache hits (`0` hits) while slowing user CPU from `85.7s` to `212.2s` due to `unsafePerformIO` + `StableName` table overhead.
   - Why: `cubicaltt` mints fresh nominal dimension serials (`Gen n`) at every `hcomp`/`comp`/`fill`/`transGlue` site and wraps walls in lazy Haskell closures whose `StableName`s differ before evaluation. You cannot bolt `hcomp` DAG sharing onto a lazy nominal `StableName` evaluator; values themselves must be α-canonically hash-consed (de Bruijn dimension levels) at construction time.
2. **`src/cubical.rs` still has no general `.ctt` (`Π`, `Σ`, `PathP`, `Glue`, `transGlue`, user HIT) front-end.**
   - `eval_signed_brunerie_beta3` in `src/cubical.rs` evaluates Ljungström–Mörtberg's simplified 2022/2023 term via a hand-coded `degree_s3` counter (`s1_mul` still panics via `unimplemented!` on multi-axis `rotLoop`). Building a strict α-canonical hash-consed evaluator for full `.ctt` (`Glue` + `transGlue`) that actually finishes all six axis orders `ijk..kji` of `fibContrHopfThree(test0To4)` is the clear next milestone.

---

## 2. Lean 4 Proofs (`lean/Alchemy/Conservation.lean`)

### What is real now (Wave 1 tautologies deleted)
- Wave 1's tautological macro relations (`MacroReactionA`, `StateChangingFig7`, `BathStep`) are **gone**.
- In Pass 2 of [`lean/Alchemy/Conservation.lean`](lean/Alchemy/Conservation.lean) (`3,927` lines, standalone Lean 4.36.0, `0 sorry`, `0 axiom`), audited blind by Kimi ([`reviews/05`](reviews/05-kimi-lean-statement-audit.md)):
  - `fig7SpliceHead_sound` certifies `WellFormed` on both inputs and both outputs directly from raw execution with zero external `Site` premises.
  - `fig7Hydrolyze` is defined purely by `GeometricCut` (**no** forward `fig7SpliceHead` replay guard!), and `fig7Hydrolyze_iff_splice` constructively proves both inverse directions plus uniqueness of `ends = tips f.leaves a`.
  - `aggregate_detailed_balance` and `closed_cycle_rates` are algebraic identities for rates defined as `p^j` / `q^j` over `Fig7Channel` lists (no dynamics is modelled); `no_constant_rates_for_changed_events` is a real negative result built from `two_water_example`.
  - `PortArena` / `WireTable` proves fixed-point-free port-involution preservation and 4-species mass conservation across executable `ANNI`, `ERAS`, `VOID`, and `COMM`.
  - Executable `checkDanosRegnier` separates Figure 7 proof nets from cyclic proof structures (`cyclic_proof_structure`, `mixed_switching_proof_structure`) by `decide`.

### What still smells / remains open
1. **General Danos–Regnier preservation is checked on examples, not proved universally.**
   - `ProofNetMol.WellFormed` formalizes signed involutive axiom matchings (cut-free proof structures). While `checkDanosRegnier` is executable in Lean, we have not yet proved in Lean that `fig7SpliceHead` preserves `checkDanosRegnier = true` for *arbitrary* universally quantified $\mathrm{MLL}^-$ proof nets. Wave three added `etaIdentity_danosRegnier` (the checker accepts every identity net), which is the base case only.
2. **Closed-box `MELL` (`src/mell.rs`) and `WholeSoupNet`'s reversible $2^z z!$ measure (`src/thermo.rs`) are tested in Rust, not yet mechanized in Lean.**
   - `PortArena` in `Conservation.lean` covers forward finite-bath `{ANNI, ERAS, VOID, COMM}`, not yet `COANNI`/`UNCOMM` bare-wire multiplicity or `MELL` promotion-box copying (`B/c`, `C/g`, `C/ax`).

---

## 3. Thermodynamics, Unseeded RAF Census & Closed-Box `MELL` (`src/{thermo,raf,mell}.rs`)

### What is real now
- **Genuine detailed balance & whole-soup port dynamics ([`src/thermo.rs`](src/thermo.rs), [`notes/05`](notes/05-reversible-whole-soup-thermodynamics.md), audited in [`reviews/06`](reviews/06-kimi-thermo-audit.md)):**
  - Reversible Figure 7 relaxes to exact Gibbs water fractions ($K \in \{1/4, 1, 4\}$, plus $N = 10^6$ bulk vessels) with zero net equilibrium flux and $\dot{\Sigma} = 10.070 \pm 0.019$ under $\Delta\mu/T = 4$ pumping.
  - `WholeSoupNet` runs asynchronous Gillespie rewrites on a single `Port(u32)` graph with zero normal-form transactions or rollbacks, dissolves 0-port vicious-circle "tar" back to the bath in `64/64` thermal runs, scales to $10^6$ live cells in `275.4 MiB` RSS, and satisfies exact steady-state entropy production $\dot{\Sigma} = a J_*$ under activated-monomer chemostatting.
- **Typed closed-box rank-1 polymorphic `MELL` reactor ([`src/mell.rs`](src/mell.rs), [`notes/06`](notes/06-closed-box-mell-flask.md)):**
  - Admits external nets via closed-box scoping + bottom-up sequent search, unifies dual port schemes with occurs check, executes all 10 local cut-elimination rules (`54` microsteps for `H + !H -> 2 H + 2 !H`, zero `clone_subgraph` shortcuts, mass-audited every microstep), and sustains `{H, K, I, !H, !K}` (`6 F -> 6 W` per balanced period).
- **Exact 1–5 cell census & Lyapunov impossibility certificate ([`src/raf.rs`](src/raf.rs), [`notes/04`](notes/04-unseeded-raf-census.md)):**
  - Enumerated all `167,682` canonical $\le 5$-cell input species; found the strict-polarity open-$\delta$ duplication counterexample `22 + 426 -> 426 + 426`; checked a stored positive integer ranking ([`experiments/raf-lyapunov/`](experiments/raf-lyapunov/)) that drops on every committed collision of the 450-species $\le 3$-cell universe with larger products discarded, so no channel subset there has $N v \ge 0$ (89–94% of the edges fall to package counting alone); verified `7` cells is a lower bound for homocollision self-amplification; built 5-cell mutual triplicators under a 3rd constructor $\gamma_2$; and certified absorption across all 80 unseeded 1–5 cell finite-bath soup runs.

### What still smells / remains open
1. **`src/mell.rs` and `src/thermo.rs` are still two separate engines.** (`src/mell_thermo.rs`, merged in wave three, is a reversible population CTMC over the five species with channels taken from the real reducer; it is not the whole-soup typed reactor described here. Its "any nonempty support regenerates all five species" result follows from giving every species a unary nucleation reverse, which is a modelling choice.)
   - `src/mell.rs` uses collision-level transactional reduction (`MellArena::collide`) with irreversible fuel consumption (`B/c` spends `1 F -> 1 W` with $k_- = 0$), whereas `src/thermo.rs` runs untyped reversible combinators in a single `WholeSoupNet`. Merging them into a **reversible whole-soup typed `MELL` CTMC** (with Boltzmann-paired box contraction $\rightleftharpoons$ uncontraction coupled to $\Delta\mu = \mu_F - \mu_W$) would unify typing, locality, and non-equilibrium statistical mechanics in one substrate.
2. **Closed-box restriction in `src/mell.rs` excludes open multi-door `!`-boxes.**
   - Restricting `!A` to closed interiors cleanly eliminates auxiliary `?`-doors and suffices for `{H, K, I, !H, !K}`, but cannot express proofs that promote a formula containing free context wires (`?B, !A`). Supporting open exponential boxes locally requires either explicit door chains or Girard/Lafont stellar ray unification (`stella`).
3. **Unseeded *de novo* emergence of a self-maintaining organisation from monomer soup has NOT occurred.**
   - That is now an empirical & mathematical negative result rather than an untested blind spot: monomer food closure (`maxRAF`) stalls at the 4 monomers across the entire $\le 5$-cell atlas, $\le 3$-cell internal reactions admit a strict Lyapunov potential, all 80 well-mixed unseeded 1–5 cell flasks froze into absorbing states, and `WholeSoupNet` under $\Delta\mu = 4$ shifts component-size distributions toward 5–16-cell oligomers without yet nucleating a heritable replicator *de novo*. Testing spatial vesicles, mineral/template surfaces, or reversible driven `MELL` soups for *de novo* nucleation is the genuine open frontier.
4. **Algorithmic micro-debts remaining in `src/mll.rs` and `src/raf.rs`:**
   - `ProofNet::verify_danos_regnier` (`src/mll.rs`) still checks $2^{\#\parr}$ switchings (capped at $24$ $\parr$-gates) rather than linear-time Danos–Regnier contractibility (Guerrini 1999 / Murawski–Ong 2006).
   - In the 5-cell (`167,682`-species) transactional universe, `core5` covered all `670,718` monomer-partner pairs and homocollision-forced doubletons, leaving multi-species ($\ge 3$-species) 5-cell hypercycles and unforced 5-cell $\times$ 5-cell doubletons open.
