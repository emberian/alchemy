# alchemy

A flask of typed terms and interaction nets where collision is cut/application and monomer mass is conserved; and, next to it, a dimension-aware sharing-graph normaliser for cubical proof terms.

Fontana and Buss's AlChemy (1994) was a flask of untyped $\lambda$-terms: two collide, one is applied to the other, the normal form goes back in. Self-maintaining organisations appeared, but untyped application duplicates and erases for free so nothing has mass. Fontana presented a linear-logic proof-net successor orally at ECAL '95 and wrote it down in Fontana & Buss (1996, IIASA WP-96-027), leaving it unimplemented. This repository builds both halves of that programme — the conserved-bath reactor and the sharing cubical evaluator — alongside machine-checked proofs and candid audits of what works and what remains open.

---

## Repository Map

- **[`notes/01-fontana-1995-and-conservation.md`](notes/01-fontana-1995-and-conservation.md)**: Primary-source audit of ECAL '95 and IIASA WP-96-027; exact equations for Fontana's two MC2 rules (orthodox $\mathrm{MLL}^-$ cut-elimination vs. Figure 7 esterification); refutation of Footnote 7's claims about `MIX`; Girard's root $\otimes$-cleavage law; Theorems 1–3 ($\Delta S = -(3\ell - 2)$ extinction, $\le N$ water-lock, and 4-species finite-bath conservation).
- **[`notes/02-conserved-bath-organisations.md`](notes/02-conserved-bath-organisations.md)**: Odd-cell parity law and small-package census; the 4-species $\gamma_1$-guarded Von Neumann polymerase–ribosome–genome organisation $\{P_{\text{copy}}, D_1, !P_{\text{copy}}, !D_1\}$ ($S \circ S = S$ under `commute_con0_con1 = false`); the $(8m + 5)$-cell replicator family $R_m$ ($R_m + R_m \to m\,R_m + E$ under `commute_con0_con1 = true`); and Theorem 4 deriving and verifying across $2 \times 10^6$ collisions the **mass-action survival phase transition at $m = 5$** ($e^*/r^* = \frac{2}{m - 2}$, $p_{\text{bath}}^* = \frac{4}{(m - 2)^2}$).
- **[`notes/03-cubical-sharing-normaliser.md`](notes/03-cubical-sharing-normaliser.md)**: Primary-source localization of the 2016 Brunerie bottleneck (`f5 = h` / `fibContrHopfThree` in `brunerie3.ctt`) vs. Ljungström–Mörtberg's $\beta_3 = -2$; why thunk-based cubical evaluators lose sharing across face-restriction permutations and disjoint outer walls (`gum`); and the `DimArena` ROBDD + `CofArena` downward-closed TDD + support-projected `CubicalEngine` design.
- **[`HORSESHIT.md`](HORSESHIT.md)**: Unvarnished audit of every current limitation, hand-coded shortcut, and open gate (`fibContrHopfThree` + `cubicaltt` vs. hand-coded $\beta_3$, near-tautological Wave 1 macro relations in `Conservation.lean` vs. proofs over `fig7SpliceHead` and port graphs, irreversible closed-box turnover vs. detailed balance, and hand-seeded vs. unseeded RAF soups).
- **[`reviews/`](reviews/)**: Cross-family adversarial audits, survey reports (GPT-6.2 Astra), and supervisor design critiques.
- **[`lean/Alchemy/Conservation.lean`](lean/Alchemy/Conservation.lean)**: Standalone Lean 4 file (`0 sorry`, zero external dependencies) proving `MllFormula` duality, Fontana's Figure 7 splice (`fig7_esterification_exact`) and left $\eta$-identity absorption (`fig7_eta_left_noop`), alongside Wave 1 counter/relation schemas (see `HORSESHIT.md` §2).
- **`src/`** (zero-dependency Rust crate `alchemy`):
  - [`src/mll.rs`](src/mll.rs): $\mathrm{MLL}^-$ and $\mathrm{MLL}_{\mathrm{MIX}}$ proof-nets, Danos–Regnier switching verifier, canonicalization modulo sequent exchange, Rule A, Rule B (Figure 7), and Girard root $\otimes$-cleavage.
  - [`src/inet.rs`](src/inet.rs): Packed `Port(u32)` arena (`CON_0`, `CON_1`, `DUP`, `ERA`), transactional finite-bath reduction with refund-first queue priority, $O(m)$ canonical package isomorphism invariant, $\gamma_1$-guarded passive genetic codes (`!π`), ribosome (`D_n`), guarded polymerase (`P_copy`), $\delta$-recruiter (`Amp_δ`), and the $(8m + 5)$-cell replicator family `replicator_m(m)`.
  - [`src/flask.rs`](src/flask.rs): Stochastic mass-action reactors (`CombinatorFlask`, `MllVessel`), conserved species-dissolution perturbation tests, algebraic closure / self-maintenance analyser, and exhaustive small-package enumerator.
  - [`src/cubical.rs`](src/cubical.rs): Free De Morgan interval ROBDDs (`DimArena`), downward-closed ternary cofibration TDDs (`CofArena`) with connection pullback and left-adjoint support projection, and memoised Kan evaluation (`CubicalEngine`).
- **[`START.md`](START.md)**, **[`TERMINAL.md`](TERMINAL.md)**, and **[`sources/`](sources/)**: Starting problem statement and forum/mailing-list archive from [nextember](https://github.com/emberian/nextember).

---

## Running It

```bash
# Verify standalone Lean 4 conservation theorems:
lean lean/Alchemy/Conservation.lean

# Run unit & integration tests:
cargo test

# Subcommands:
cargo run -- fig7             # Fontana's Figure 7 reaction, Rule A extinction & Rule B water-lock
cargo run -- replicator       # 29-cell replicator period 2 R + E -> 3 R + 2 E -> 2 R + E
cargo run -- genetic          # Polarity-strict 4-species {P_copy, D_1, !P_copy, !D_1} & repair
cargo run -- enumerate        # Canonical reduced 1-root package census (1..=3 cells)
cargo run -- --release phase 200000  # Mass-action survival bifurcation across m = 2..6
cargo run -- cubical          # 4D cube face-walk memoisation & signed Brunerie β₃ = -2
```

---

## Relation to Sister Repositories & Next Directions

`alchemy` shares mathematical joints and concrete engineering seams with four sister repositories:

1. **[`obend`](https://github.com/emberian/obend) (*Objective Bend*)**
   - *Interaction-combinator arena & silicon fabric:* `Obend/Hardware/Hvm/{Inet,Net,Model,Lower}.lean` and `HvmStrongConfluence.lean` mechanize port-graph simulation (`inetOfHvm_sound`) and strong confluence for `{ERA, CON, DUP}`, alongside `SiliconElabFabric` / `ExprCAM` hardware lowering (directly addressing `START.md` Find 21 on graph-reduction hardware without a program counter). `alchemy`'s `src/inet.rs` adds the 4-component finite monomer bath and root `⊗`-cleavage; porting `Inet.lean`'s port-graph representation into `lean/Alchemy/` will upgrade `Conservation.lean` from 4-vector accounting to full arena refinement.
   - *Cubical face classifiers:* `Obend/Core/Cubical2LTT.lean` proves downward-closed subcomplex laws and 2-word `FaceIdeal4Exec` (`(UInt64, UInt32)`) bitmask operations on `{0, 1, *}^4`. `alchemy`'s `CofArena` (`src/cubical.rs`) generalizes `FaceIdeal4` to arbitrary dimension depth $d$ via canonical ternary decision diagrams (and can inline `FaceIdeal4Exec` as an unboxed fast path for $d \le 4$).

2. **[`minidregg`](https://github.com/emberian/minidregg) (*Mini*) & [`dregg`](https://github.com/emberian/dregg) (*Dragon's Egg* / `breadstuffs`)**
   - *Physical conservation as deterministic grain gas & storage deposits:* In `minidregg` (`grain-runtime`) and `dregg` (`dregg-turn`), sandboxed turns require witnessed compute and memory bounds. In a conserved-bath combinator arena, peak live memory cannot exceed `initial_mass` even mid-reduction, while `COMM` working capital is borrowed from and `ANNI`/`VOID` refunds are returned to an explicit capability-held `Bath` vector.
   - *Capability membranes ("The Barrier of Objects"):* In `cmd_soup`'s seeded 7-species run (`R29, E, I, K, Δ, !Δ, D1`), bare 1-cell erasers $\epsilon$ under Lafont's `ERAS` rule digest unguarded operators down to `1 x E`. Testing whether capability-bounded vesicles (`dregg` cells exchanging only $\gamma_1$-guarded or typed packages) or modified erasure rules support *de novo* emergence is an open experiment.
   - *Checked normalisation receipts:* Exporting linear-size DAG evaluation witnesses from `CubicalEngine` fits `minidregg`'s neutral `CandidateComputation` contract (verify the shared DAG trace without trusting the normaliser or re-expanding a tree).

3. **[`stella`](https://github.com/emberian/stella) (*Stellar Resolution / Transcendental Syntax*)**
   - Girard's stellar resolution represents multiplicative–exponential nets as constellations of polarised rays interacting by first-order unification (`START.md` Find 8). Connecting `stella`'s polarised first-order ray unifier ($O(n)$ Paterson–Wegman DAG unification) to `alchemy`'s `CombinatorFlask` supplies the missing rank-1 polymorphic $\mathrm{MELL}$ collision guard (`!a ⊸ (a ⊗ a ⊗ !a ⊗ !a)`), blocking nonsensical untyped erasures while keeping collision admission linear-time.

### Immediate Open Directions
- **Full `.ctt` / `Glue` / `transGlue` front-end on `CubicalEngine`:** Load `brunerie3.ctt` directly and run `fibContrHopfThree(test0To4)` across all six axis orders `ijk..kji` to measure exact `(box, DimSub, projected_Cof)` sharing vs. `transGlue` misses on the unmodified 2016 bottleneck.
- **Multi-vesicle spatial flasks & rank-1 MELL port unification:** Test *de novo* emergence of autocatalytic cycles from random 1–5 cell soups inside coupled compartments (`rayon` across 1,024 vesicles) and under rank-1 MELL port-scheme unification.
- **Lean port-graph refinement & linear-time Danos–Regnier:** Upgrade `Conservation.lean` to prove port-graph refinement over `Port(u32)` arenas, and replace $2^{\#\parr}$ switching enumeration in `src/mll.rs` with Guerrini / Murawski–Ong linear-time contractibility.
