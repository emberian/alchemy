# alchemy

A flask of typed proof-nets and interaction nets where collision is cut/application, monomer mass is conserved, and reversible dynamics obey detailed balance; and, next to it, a dimension-aware sharing-graph normaliser and `mortberg/cubicaltt` memoisation study for cubical proof terms.

Fontana and Buss's AlChemy (1994) was a flask of untyped $\lambda$-terms: two collide, one is applied to the other, the normal form goes back in. Self-maintaining organisations appeared, but untyped application duplicates and erases for free so nothing has mass. Fontana presented a linear-logic proof-net successor orally at ECAL '95 and wrote it down in Fontana & Buss (1996, IIASA WP-96-027), building a Damas–Milner prototype (`MC1`) while leaving the linear-logic proof-net chemistry (`MC2`) unimplemented. This repository builds both halves of the programme in [`START.md`](START.md) — conserved-bath and thermodynamically reversible proof-net/combinator reactors alongside cubical sharing-graph normalisers — with standalone Lean 4 proofs and cross-family adversarial audits (**GPT-6.2 Astra**, **Kimi**, **Claude**, and **Gemini 4 Carbon (High)**).

### Status after wave three (2026-11-28)

Wave three (Claude Fable 5.2) merged the two side branches, rebuilt on the build box and re-read the claims.

- Merged: `src/mell_thermo.rs` and [`notes/08`](notes/08-reversible-mell-thermodynamics.md) (Devin: a reversible population CTMC over the five closed-box MELL species), and `etaIdentity_danosRegnier` (Kimi: the Lean Danos–Regnier checker accepts every identity net).
- Checked: `lean/Alchemy/Conservation.lean` checks under Lean 4.36.0 with no `sorry`; seven mutation plants turn it red. The four `mell_thermo` tests pass. Nothing else in the Rust crate was re-run in this wave.
- Lean statements read as an outsider: doc comments in the file now say which headlines are theorems about executable functions and which are identities, arithmetic or `decide` on one example (table below). The Lean and the Rust are separate; nothing links them.
- The 3-cell ranking of [`notes/04`](notes/04-unseeded-raf-census.md) is now stored and replayed by a separate script ([`experiments/raf-lyapunov/`](experiments/raf-lyapunov/)); 89–94% of it is package counting.
- cubicaltt ([`notes/07`](notes/07-cubicaltt-fibcontr-experiment.md) §5, [`RESULTS.md`](experiments/cubicaltt-sharing/canon/RESULTS.md)): unpatched upstream finishes four of the six axis orders (`kij` and `kji` too); `ijk` and `jik` were killed by the memory cap at 8 GB and at 20 GB. Keys up to renaming make the `hcomp` and `transGlue` memo tables hit, but that evaluator is slower than upstream, unfinished and unverified (branch `wip/cubicaltt-canon-memo`). **`ijk` and `jik` still do not finish.**
- Wave-two numbers below (thermodynamics, MELL period, census) are as reported by that wave's sessions and logs; they were not re-run.

What remains open is in [`OPEN.md`](OPEN.md).

### Status after wave two

Wave two answered a review steer (reply in [`reviews/03`](reviews/03-response-to-claude-review.md)). Gemini 4 Carbon (High) supervised; GPT-6.2 Astra wrote most of the code, proofs and notes; Kimi wrote the blind and adversarial audits ([`reviews/04`](reviews/04-kimi-blind-framing-and-closed-box-mell.md)–[`06`](reviews/06-kimi-thermo-audit.md)).

- Reversible thermodynamics ([`notes/05`](notes/05-reversible-whole-soup-thermodynamics.md), Astra): the run logs show water fraction 0.24994 ± 0.00007 at K = 1 over 10^6 proof nets, entropy production 10.0700 ± 0.0189 against 10.0708, and a 10^6-cell whole-soup graph growing to 1,480,371 ± 133 cells.
- Closed-box MELL reactor ([`notes/06`](notes/06-closed-box-mell-flask.md), Astra): the 54-step `H + !H` reaction, six-call period and 10,000-encounter run are reported by the worker ([`reviews/08`](reviews/08-astra-thermo-and-mell-completion-reports.md)).
- Unseeded census ([`notes/04`](notes/04-unseeded-raf-census.md), Astra): the census log shows 167,682 species and 28,117,253,124 ordered pairs. The gamma-2 triplicators are reported by the session.
- cubicaltt, first pass (Astra): [`results.json`](experiments/cubicaltt-sharing/results.json) holds the 545,101 / 438,692 upstream counts and the 550,308 → 3,676 and 443,899 → 3,570 class counts. Its StableName memo layer got no hits on `hcomp`.

---

## Repository Map

### Notes
- **[`notes/01-fontana-1995-and-conservation.md`](notes/01-fontana-1995-and-conservation.md)**: Primary-source audit of ECAL '95 and IIASA WP-96-027; exact equations for Fontana's two MC2 rules (orthodox $\mathrm{MLL}^-$ cut-elimination vs. Figure 7 esterification); analysis of Footnote 7 (`MIX`); root $\otimes$-cleavage; and Theorems 1–3 ($\Delta S = -(3\ell - 2)$ extinction, $\le N - N_\eta$ water-lock, and 4-species finite-bath conservation).
- **[`notes/02-conserved-bath-organisations.md`](notes/02-conserved-bath-organisations.md)**: Odd-cell parity law; the 4-species $\gamma_1$-guarded Von Neumann polymerase–ribosome–genome set $\{P_{\text{copy}}, D_1, !P_{\text{copy}}, !D_1\}$ ($S \circ S = S$ under `commute_con0_con1 = false`); the $(8m + 5)$-cell replicator family $R_m$ ($R_m + R_m \to m\,R_m + E$ under `commute_con0_con1 = true`); and the irreversible kinetic survival threshold at $m = 5$ ($e^*/r^* = \frac{2}{m - 2}$).
- **[`notes/03-cubical-sharing-normaliser.md`](notes/03-cubical-sharing-normaliser.md)**: Localization of the 2016 Brunerie bottleneck (`f5 = h` / `fibContrHopfThree` in `brunerie3.ctt`) vs. Ljungström–Mörtberg's $\beta_3 = -2$; why thunk-based cubical evaluators lose sharing across face-restriction permutations and disjoint outer walls (`gum`); and the `DimArena` ROBDD + `CofArena` downward-closed TDD + support-projected `CubicalEngine` design.
- **[`notes/04-unseeded-raf-census.md`](notes/04-unseeded-raf-census.md)**: Exact 1–5 cell canonical species census (`4 + 0 + 446 + 0 + 167,232 = 167,682` input species; $2.81 \times 10^{10}$ ordered pairs); strict-polarity open-$\delta$ duplication counterexample (`22 + 426 -> 426 + 426`); Hordijk–Steel `maxRAF` / `irrRAF` food-closure vs. stoichiometric regeneration; a stored, independently replayed integer ranking ([`experiments/raf-lyapunov/`](experiments/raf-lyapunov/)) showing that no flux regenerates its reactants among the 450 $\le 3$-cell species when larger products are discarded (about nine tenths of its edges fall to package counting alone); complete 5-cell homocollision diagonal (`7`-cell lower bound); 3rd-constructor $\gamma_2$ 5-cell mutual triplicators ($P + Q \to 3Q,\; Q + P \to 3P$); and 80 unseeded finite-bath soup trajectories.
- **[`notes/05-reversible-whole-soup-thermodynamics.md`](notes/05-reversible-whole-soup-thermodynamics.md)**: Reversible Figure 7 esterification $\rightleftharpoons$ hydrolysis CTMC (Gibbs equilibrium water fraction, $N = 10^6$ bulk scaling, and driven entropy production $\dot{\Sigma} = 10.070 \pm 0.019$ at $\Delta\mu/T = 4$); and **`WholeSoupNet`**, a single-graph asynchronous reversible combinator CTMC abolishing normal-form-or-rollback transactions, dissolving 0-port vicious-circle "tar" in 64/64 thermal runs, scaling to $10^6$ live cells (`275.4 MiB` RSS), and sustaining $\dot{\Sigma} = a J_* > 0$ under activated-monomer chemostatting.
- **[`notes/06-closed-box-mell-flask.md`](notes/06-closed-box-mell-flask.md)**: Unit-free, one-sided rank-1 polymorphic **closed-box `MELL` proof-net reactor** (`{H, K, I, !H, !K}`), where collision is `Cut`, box contraction consumes `1 F -> 1 W` and copies interiors step-by-step via local `Copier` ($\delta$) waves (`54` microsteps for `H + !H -> 2 H + 2 !H`), and the 6-call period restores all 5 species and all 9 structural monomer reserves while converting `6 F -> 6 W`.
- **[`notes/07-cubicaltt-fibcontr-experiment.md`](notes/07-cubicaltt-fibcontr-experiment.md)** & **[`experiments/cubicaltt-sharing/`](experiments/cubicaltt-sharing/)**: Fork of `mortberg/cubicaltt` (`branch pi4s3_nobug`, commit `6f4b9609`) testing trimmed-`Env`, face, readback, and 64-bit `supportSkip` memoisation on `fibContrHopfThree(test0To4)` across all six axis orders `ijk..kji`: proves **$124\times\text{–}150\times$ α-DAG `VHComp` redundancy** (`550,308 -> 3,676` on `ikj`, `443,899 -> 3,570` on `jki`, with zero upstream GHC heap sharing), and a StableName memo layer that scores `0 / 641,569` on `hcomp`. Wave three (§5): four orders finish unpatched, `ijk` and `jik` exceed 20 GB; keys up to renaming do hit, but the intermediate Kan problems are mostly distinct (124,399 distinct `hcomp` problems against 3,676 classes in the result), so the memo does not finish the two open orders.

- **[`notes/08-reversible-mell-thermodynamics.md`](notes/08-reversible-mell-thermodynamics.md)** (Devin): `src/mell_thermo.rs`, a reversible population CTMC over `{H, K, I, !H, !K}` whose channels come from the real reducer; balance checked edge by edge on a 26-state sector. It is a population model over five species, not a reversible proof-net reactor.

### Audits, Proofs & Source Code
- **[`HORSESHIT.md`](HORSESHIT.md)**: Unvarnished self-audit separating what is proved and measured today from what still smells or remains open after Wave 2.
- **[`reviews/`](reviews/)**: Archived cross-family design surveys, blind framing critiques, adversarial Lean & statistical-mechanics audits, and worker completion reports (`01`–`08`).
- **[`lean/Alchemy/Conservation.lean`](lean/Alchemy/Conservation.lean)**: Standalone 3,927-line Lean 4.36.0 development (`0 sorry`, `0 axiom`, no Mathlib) proving:
  - elementary `StepA` / `ReductionTrace` cut-decay bounds and external-head graph-cut losses (`ruleA_primary_decay`),
  - raw `fig7SpliceHead_sound`, signed literal/link/gate conservation (`fig7_conservation`), two-sided $\eta$-absorption (`fig7_eta_left_noop`, `fig7_eta_right_noop`), executable `checkDanosRegnier` separating Figure 7 proof nets from cyclic proof structures, and the `Fig7Chain` water-lock bound (`fig7_water_lock_bound`),
  - standalone geometric Figure 7 hydrolysis (`GeometricCut` / `fig7Hydrolyze` **without** forward-replay guards), the two-sided `fig7Hydrolyze_iff_splice` bijection, a balance identity for rates defined as `p^j` / `q^j` against the weight `p^η q^(L−η)` (`aggregate_detailed_balance`, `closed_cycle_rates`; no Markov chain or reactor is modelled in the file), and the `two_water_example` obstruction to constant unequal rates (`no_constant_rates_for_changed_events`),
  - explicit `PortArena` / `WireTable` local rewrites (`ANNI`, `ERAS`, `VOID`, `COMM`) preserving fixed-point-free port involutions and 4-species cell+bath mass (`concrete_step_conservation`). This is a Lean model of the rules; nothing links it to `src/inet.rs`,
  - `etaIdentity_danosRegnier`: the executable Danos–Regnier checker accepts the identity net of every formula (identity nets only; preservation of the criterion by `fig7SpliceHead` on arbitrary nets is open).
- **`src/`** (zero-dependency Rust crate `alchemy`, 27 unit & integration tests):
  - [`src/mll.rs`](src/mll.rs): $\mathrm{MLL}^-$ and $\mathrm{MLL}_{\mathrm{MIX}}$ proof-nets, Danos–Regnier switching verifier, canonicalization modulo sequent exchange, Rule A, Rule B (Figure 7), and root $\otimes$-cleavage.
  - [`src/inet.rs`](src/inet.rs): Packed `Port(u32)` arena (`CON_0`, `CON_1`, `DUP`, `ERA`), transactional finite-bath reduction, canonical package isomorphism, guarded genetic codes, and $(8m+5)$-cell replicators.
  - [`src/flask.rs`](src/flask.rs): Mass-action `CombinatorFlask` and `MllVessel`, perturbation tests, and baseline package enumerator.
  - [`src/raf.rs`](src/raf.rs): Ordered principal-tree 1–5 cell enumerator (`167,682` species), colour-domain shape sweeper, Hordijk–Steel `maxRAF`/`irrRAF` analyser, integer perceptron Lyapunov ranker, $\gamma_2$ constructor studies, and certified-absorption unseeded soup runner.
  - [`src/thermo.rs`](src/thermo.rs): Occurrence-labeled and bulk ($N = 10^6$) reversible Figure 7 CTMCs plus `WholeSoupNet` asynchronous reversible port-graph CTMC (`ANNI/COANNI`, `COMM/UNCOMM`, `ERAS/COERAS`, `VOID/COVOID`, `APP/UNAPP`, `CLEAVE/UNCLEAVE`) with activated-monomer chemostatting.
  - [`src/mell.rs`](src/mell.rs): Closed-box rank-1 polymorphic `MELL` proof-net validator (bottom-up sequent search + box-scoping), first-order polarity-aware unifier with occurs check, 9-kind metered local cut-elimination (`Copier`/`Eraser` frontier waves), and `{H, K, I, !H, !K}` metabolic reactor.
  - [`src/cubical.rs`](src/cubical.rs): Free De Morgan interval ROBDDs (`DimArena`), downward-closed ternary cofibration TDDs (`CofArena`), and support-projected Kan evaluation (`CubicalEngine`).
- **[`START.md`](START.md)**, **[`TERMINAL.md`](TERMINAL.md)**, and **[`sources/`](sources/)**: Starting problem statement and forum/mailing-list archive from [nextember](https://github.com/emberian/nextember).

---

## Running It

```bash
# Verify standalone Lean 4.36.0 proofs (0 sorry, 0 axioms):
lean lean/Alchemy/Conservation.lean

# Run all 27 unit & integration tests (release mode recommended for trajectories):
cargo test --release

# Core subcommands:
cargo run --release -- fig7              # Fontana's Figure 7 reaction, Rule A extinction & Rule B water-lock
cargo run --release -- mell              # Closed-box rank-1 MELL {H, K, I, !H, !K} 6-fuel period & 10k run
cargo run --release -- thermo help       # Reversible Figure 7 & WholeSoupNet CTMC experiments (fig7|bulk|balance|tar|drive|scale)
cargo run --release -- raf census        # 1..=5 cell species census (also: small | food | core5 | diagonal | gamma2 | soups)
cargo run --release -- replicator        # 29-cell replicator period 2 R + E -> 3 R + 2 E -> 2 R + E
cargo run --release -- genetic           # Polarity-strict 4-species {P_copy, D_1, !P_copy, !D_1} & repair
cargo run --release -- phase 200000      # Irreversible mass-action survival bifurcation across m = 2..6
cargo run --release -- cubical           # 4D cube face-walk memoisation & signed Ljungström–Mörtberg β₃ = -2
```

---

## Relation to Sister Repositories & Next Directions

1. **[`obend`](https://github.com/emberian/obend) (*Objective Bend*)**
   - *Cubical DAG representation:* [`notes/07`](notes/07-cubicaltt-fibcontr-experiment.md) measured on `mortberg/cubicaltt` that StableName keys score `0` hits on `hcomp`/`transGlue`, and that keys up to renaming hit but do not carry the $150\times$ redundancy of the normal form back into the computation, because the intermediate Kan problems are mostly distinct. Whether `obend`'s `Cubical2LTT.lean` or `src/cubical.rs`'s decision-diagram representation changes that is untested.
   - *Silicon interaction-net fabric:* `Obend/Hardware/Hvm/{Inet,Model,Lower}.lean` + `lean/Alchemy/Conservation.lean`'s `PortArena` together model finite-bath local port rewiring without a program counter (`START.md` Find 21).
2. **[`minidregg`](https://github.com/emberian/minidregg) (*Mini*) & [`dregg`](https://github.com/emberian/dregg) (*Dragon's Egg* / `breadstuffs`)**
   - *Conserved structural baths + fuel tokens as capability gas:* `src/mell.rs` separates conserved 9-kind structural graph memory from dissipative fuel `F -> W` spent strictly at `Box ⋈ Contract` (`B/c`), matching `minidregg` / `dregg`'s separation between bounded storage deposits and per-turn compute gas.
   - *Spatial vesicles:* `notes/04` showed that well-mixed unseeded 1–5 cell flasks freeze into absorbing states across all 80 runs; coupling compartments with selective capability membranes (`dregg` cells) is the natural setting to test spatial selection over `WholeSoupNet`.
3. **[`stella`](https://github.com/emberian/stella) (*Stellar Resolution / Transcendental Syntax*)**
   - `src/mell.rs` implements polarized rank-1 unification and local `Copier`/`Eraser` waves for closed-box `MELL`; extending to Girard's stellar ray constellations (`stella`) generalizes closed promotion boxes to open multi-door exponential nets via Paterson–Wegman DAG unification.
