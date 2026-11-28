# Adversarial Statistical-Mechanics Audit of `src/thermo.rs` and `notes/05`

*Independent cross-family statistical-mechanics and detailed-balance audit written by **Kimi** (`kimi 2.5.3`) against [`src/thermo.rs`](../src/thermo.rs) and [`notes/05-reversible-whole-soup-thermodynamics.md`](../notes/05-reversible-whole-soup-thermodynamics.md), including external multi-bare-wire and molecular-automorphism property checks.*

---

## Verdict

**No stationary-measure, detailed-balance, inverse-multiplicity, or population-stoichiometry defect was found in the core model.** The propensities in `WholeSoupNet`, including the awkward cap-cap, wired-eraser, and square-anchor cases, implement the measure asserted in the note. `FigurePopulation` is also correct for the stated **occurrence-labeled** CTMC: there is no missing or extra `|Aut(M)|` divisor.

One scope caveat existed outside the reported Figure 7 numbers: the pooled, water-weighted entropy estimator in `figure_experiment` was exact for single-water (`|d| = 1`) edges, and needed separate `|d|` bins to generalize to `|d| = 2` or mixed-`|d|` networks *(resolved in follow-up by binning `flux_counts` by `|dw|` step size)*.

## 1. Labeled-graph measure and every `WholeSoupNet` pair

The state weight is

\[
\Omega(G)=e^{-hL}V^{(F-D)/2}(2^zz!)^{-1},
\]

with the additional factor \(p_g^{-B_0}\) in the activated-monomer reference ensemble. Fixed skeleton IDs and fixed skeleton slots mean that no further cell, wire, or external-graph automorphism factor is allowed. Only anonymous bare-wire flips and permutations are quotiented, exactly by \(2^zz!\). The state key in `src/thermo.rs` implements precisely that quotient.

For each pair below, the volume exponent follows directly from the live-port change, and the binding factor follows from `exp[-h ΔL/2]`.

| Pair | Audit result |
|---|---|
| **APP / UNAPP** | **Balances.** APP has `(ΔL,ΔD,ΔF)=(1,3,-1)`, hence measure factor `e^{-h}V^{-2}`. `(F)_2` is the ordered cap choice used by `Bag::pair`; `B_0` is the labeled bath choice. UNAPP chooses one indexed root, giving `R_0`. The cap left at the root and the cap deleted are asymmetric, so no unordered-pair correction is needed. |
| **CLEAVE / UNCLEAVE** | **Balances, with the directions reversed relative to APP.** UNCLEAVE has the same `(1,3,-1)` changes and `(F)_2B_1/V^2`; CLEAVE has `R_1`. Slot conventions and `transfer` agree on both sides. |
| **ANNI-k / COANNI-k** | **Balances in all three topologies.** COANNI has `(ΔL,ΔD,ΔF)=(2,6,0)`, hence `e^{-2h}V^{-3}` before bath/charge factors. The sampler uses `4W(W-1)`, `12W`, and `3` named embeddings. `B(B-1)/2` is correct even though `fire` makes an ordered draw: sorting the two cell IDs makes each unordered pair occur twice, cancelling the ordered-draw probability. |
| **ERAS-k / COERAS-k** | **Balances.** A live ternary cell is exchanged for a unary eraser, so COERAS has `ΔD=2`, `ΔL=ΔF=0`. Its `V^{-2}` against ERAS's `V^{-1}` gives the required net `V^{-1}`. `E(E-1)` must be ordered: the first eraser stays attached to the new principal and the second is refunded, so exchanging their labels generally gives another labeled precursor. |
| **VOID / COVOID** | **Balances.** COVOID has `(ΔL,ΔD)=(2,2)` and therefore `V^{-1}`; the unordered labeled bath pair gives `B_ε(B_ε-1)/2`. VOID has one indexed principal cut per eraser pair. |
| **COMM-j,k / UNCOMM-j,k** | **Balances.** COMM has `(ΔL,ΔD,ΔF)=(2,6,0)`, hence `V^{-3}`. The principal cut and the two labeled bath cells give `C_{jk}B_jB_k`. Reversal needs no volume or bath factor. |

### COANNI cap-cap wires

This case is correct and is where a naive named-port calculation usually fails. If a COANNI embedding consumes `b` of the `z` bare wires, then `z'=z-b`. The measure therefore gains

\[
\frac{2^zz!}{2^{z-b}(z-b)!}=2^b(z)_b.
\]

Aggregating the named wire draws over bare-wire flips and permutations produces exactly this factor. This holds for `b=0,1,2`, including the two-distinct-wire case where both selected wires are cap-cap. The one-wire case supplies the single flip/falling-factor contribution; the zero-wire case leaves `z` unchanged. No extra manual factor belongs in the displayed total hazard.

### ERAS with the two erasers wired together

`transfer` detects that the opposite of one old interface is the other old interface and emits one internal link between the two new auxiliary positions. COERAS consequently creates the required self-wire on the incorporated cell. This is not a collision or half-pair case: the ordered eraser labels still distinguish which one is refunded. The `E(E-1)` propensity remains exact.

### Square symmetries and overlap

`S_{jk}` in the code is the number of **oriented** squares, not the number of unoriented geometric four-cycles. Each intact square has two low-kind cells, and both pass `square`; therefore the motif bag contains two anchors per geometric square. The two UNCOMM choices refund different labeled `j` skeletons and generally lead to different labeled precursors. Counting both is mandatory. External symmetries do not justify division because skeleton labels remain physical microstate coordinates.

Two distinct geometric squares cannot share a cell under these rules: a cell's two auxiliary interfaces uniquely determine the candidate square, and the kind ordering `j<k` prevents a cell from acquiring a second role in another square type. Apparent overlap is the two-anchor representation of the same square. `transfer` also preserves arbitrary external principal wiring and aliased interfaces, so external wiring does not change the count.

## 2. `FigureVessel` and `FigurePopulation`

### Inverse `unsplice`

The reverse enumeration is complete for the forward rule and retains the correct multiplicity:

- It undoes leaf splices in reverse index order.
- The mutable edge list includes wires created by later insertions, so internal axiom links and subdivided wires are reachable.
- Atom matching and polarity orientation select exactly the legal oriented wire.
- The base case requires distinct valid precursor molecules and replays the actual forward `splice`, demanding equality with the **entire labeled target matching**. This rejects spurious reconstructions.
- `neighbors` does not deduplicate parallel histories or site channels; `compile` aggregates their counts. Thus multiplicities survive rather than being collapsed by state keys.

Undoing a deterministic forward splice supplies the corresponding reverse wire at every step, giving completeness; forward replay supplies soundness and pairing to the original root-pair channel. The existing reverse-count tests and an additional external symmetric-net compile check passed.

### Homodimers, heterodimers, and `Aut(M)`

`FigurePopulation::rates` uses

\[
{n_i\choose 2}\quad(i=j),\qquad n_in_j\quad(i\ne j),
\]

then multiplies by `c.sites`. `discover` constructs one labeled unordered representative pair and obtains `c.sites` by counting all conclusion-site embeddings. This is exactly the labeled projection.

The `Aut(M)` subtlety is real but the code is right: **`c.sites` must not be divided by `|Aut(M)|`.** `species_key` quotients conclusion exchange only to define a species. Within an actual vessel, conclusion occurrences and molecule copies remain labeled. Automorphic reaction sites therefore remain distinct microscopic channels, even when their population outputs coincide. For a homodimer, each unordered labeled molecule pair has the full site count; the only factor `1/2` is the unordered molecule-pair factor already in `n(n-1)/2`. Dividing again by an internal automorphism group would double-quotient the state space and break the claimed projection.

An external check used the valid proof net

\[
\vdash A\otimes A,\ A^\perp,\ A^\perp,
\]

whose two negative conclusions have a swap automorphism. Across its reachable labeled class, summed microscopic propensities matched every discovered population channel exactly. Count-preserving labeled jumps are correctly omitted because they induce no population-count transition.

## 3. Chemostats and entropy production

### `WholeSoupNet::fuel`: exact local detailed balance

Let `p_g=(1+e^a)^{-1}` and `p_*=e^ap_g`, and use the passive reference weight `Ω_0=Ω p_g^{-B_0}`. Every ground-only passive edge balances against `Ω_0`: one consumed ground `γ_0` contributes `p_g`, two consumed in COANNI contribute `p_g^2`, and COMM/COERAS consume only one `γ_0`. The code applies precisely those factors.

For activated APP,

\[
\frac{q_*^+(G,H)}{q_*^-(H,G)}
=e^a\frac{\Omega_0(H)}{\Omega_0(G)}.
\]

Ground APP/UNAPP has the corresponding ratio without `e^a`. Therefore activated UNAPP must have the **same unweighted root hazard as ground UNAPP**, not a factor `p_*` or `p_g`. The implementation does this correctly by creating parallel `Split(0,false)` and `Split(0,true)` clocks with rate `R_0`. Multiplying the reverse rates by reservoir fractions would violate channel-level local detailed balance.

At a stationary state, summing stochastic entropy production over every graph edge makes all state-function terms telescope. Passive channels have zero affinity and activated APP has affinity `a`, hence

\[
\boxed{\dot\Sigma=a(J_*^+-J_*^-)=aJ_*}
\]

exactly. A nonzero ground APP current does not add another reservoir term. The drive experiment's signed activated-event count divided by physical holding time is the correct estimator. Away from stationarity, `aJ_*` is medium entropy production and omits the system Shannon-entropy derivative; the note appropriately claims the steady-state formula.

### `FigureNetwork::pump`: rates exact, pooled estimator qualification

For `d=w'-w`, the two pathways have per-site rates

\[
q_0=mK^{d/2},\qquad q_p=mK^{d/2}e^{-ad/2}.
\]

Their **summed** forward/reverse ratio is `(K e^{-a/2})^d`, so the stationary law is exactly

\[
\pi_a(G)\propto (K e^{-a/2})^{w(G)}.
\]

The individual pathways need not balance separately under `π_a`; their opposing currents are the driven cycle. The implementation and the note's effective equilibrium constant are correct.

Pooling directional fluxes weighted by `|d|` is exact on `|d| = 1` edges, whereas networks containing `|d| = 2` channels require binning event counts separately by step size `|d|` before applying `(J^+ - J^-)\ln(J^+/J^-)`.

## 4. Verification and limits

- Read `src/thermo.rs` and `notes/05-reversible-whole-soup-thermodynamics.md` in full.
- Ran all 24 existing tests on the current tree with build output redirected outside the repository: all passed.
- In a temporary external copy, exhaustively enumerated production-sampler choices for three-bare-wire COANNI quotients and mixed APP/COANNI/VOID inventories, and checked the exact weights on every generated edge. Also compiled a symmetric proof-net class and compared every population transition with the labeled sum. These targeted checks passed.
