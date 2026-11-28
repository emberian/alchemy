# Reversible closed-box MELL thermodynamics

`src/mell_thermo.rs` unifies the two engines from [note 06](06-closed-box-mell-flask.md) and [note 05](05-reversible-whole-soup-thermodynamics.md): every ordered reactive channel of the five-species closed-box MELL support `{H, K, I, !H, !K}` is discovered by the real transactional reducer `MellArena::collide` and paired with its exact microscopic reverse in one continuous-time Markov chain (`MellThermoReactor`). Run `cargo run --release -- mell-thermo` for the channel table and a sampling demo; `cargo test --release -- mell_thermo` runs the measurements below.

## Nine reversible channels, discovered not declared

| Channel | Products | m (F→W) | Net Δb (9 kinds) | Peak reserve |
|---|---|---:|---|---|
| H !H | 2 H + 2 !H | 3 | [0,6,2,1,4,6,0,0,0] | [3,9,2,3,6,6,0,7,0] |
| H !K | 2 K + 2 !K | 3 | [0,−3,5,1,−2,−3,3,0,0] | [3,1,5,3,0,0,3,3,0] |
| K !H | I | 0 | [0,−3,−2,−1,−2,−3,−1,0,0] | [2,1,0,0,0,0,0,0,7] |
| K !K | I | 0 | [0,0,−3,−1,0,0,−2,0,0] | [2,1,0,0,0,0,0,0,3] |
| I X (5×) | X | 0 | [0,0,−1,0,0,0,0,0,0] | [2,1,0,0,0,0,0,0,0] |

`Δb` is the net 9-kind structural monomer exchange `mass(products) − mass(reactants)`, negative when the forward jump refunds cells to the bath. The `I + X → X` rows erase an `I` (net `−1` par cell); their reverses are unary nucleation events `X → I + X` that every nonempty species can fire — this turns out to matter below.

## Measure and propensities

On a conservation sector `B_k = M_k − Σ_s m_{s,k} n_s ≥ 0` (bath monomers are indistinguishable counts, so `B` is a function of `n`), the equilibrium law is

```
π₀(n) ∝ ∏ₛ (V e^{−h‖s‖})^{nₛ} / nₛ!,
```

with volume `V`, monomer binding energy `h` per incorporated cell, and `‖s‖` the total structural mass of species `s`. Both directions of every channel use falling-factorial mass action,

```
q = c · ∏ₛ (nₛ)_{νₛ} / V^{Σν − 1},     c⁺/c⁻ = e^{−h·Δm} e^{mΔμ},
```

normalizing `c⁻ = 1`. The `V` powers cancel out of the balance ratio, and `(n_H)₂(n_!H)₂` supplies the `2!`-type symmetry factors of `2 H + 2 !H` reversals. Enabling conditions use the *measured* transactional reserves: the forward jump requires `B_k ≥ peak_k` (the actual peak borrowed by the reducer), and the reverse jump — taken to traverse the mirror image of the forward trajectory — requires `B_k + Δb_k ≥ peak_k`. A pleasant consequence: **any state reached by a firing automatically satisfies the mirror gate**, so every edge in the state graph exists in both directions and each reachable sector is automatically symmetric.

In the closed box, `F + W` is conserved and forward/reverse are gated on `F ≥ m` / `W ≥ m`; states are pairs `(n, F)`. Under a chemostat (`fuel_total = None`), the forward rate constant picks up `e^{mΔμ}` and the reverse draws `W` from the reservoir, so

```
q⁺(n)/q⁻(n′) = e^{mΔμ} · π₀(n′)/π₀(n).
```

A full six-call metabolic period (`H !H`, `H !K`, `K !H`, `K !K`, and two `I` turnovers) returns all `n_s` and all `B_k` to their start while converting `6 F → 6 W`: cycle affinity exactly `6Δμ`, and steady-state entropy production `Σ̇ = Δμ·J_F = 3Δμ(J_{H!H} + J_{H!K})`.

## Exact balance on a finite sector

Enumerating the grand-canonical sector from `[1,1,1,1,1]` with totals `M = [4,14,9,5,10,12,2,7,7]` gives **26 reachable population states and 252 directed edges** (checked at `h ∈ {0, 0.25, 0.7}`; the enabled graph is `h`-independent):

- 9-kind mass conservation holds at every state (`bath_of(n) + live(n) = M`).
- `ln π₀(n) + ln q⁺(n) = ln π₀(n′) + ln q⁻(n′)` to `< 10⁻⁹` on **every** edge.
- The uniformized CTMC stationary law (`I + Q/r` power iteration) equals normalized `π₀` to `2.1×10⁻¹⁴`.
- A 20×10⁶-jump Gillespie run reproduces the Gibbs law with **occupation TV = 0.0023** and zero net fuel current (`J_F ≈ 0` at `Δμ = 0`).

## Driven sweep (chemostat, 8 seeds each, means ± SD)

`V = 64`, `h = 0.25`, start `[8;5]` on `[64;9]` bath, 2×10⁵ measured jumps after burn-in:

| Δμ | n_H | J_F | J(H!H) | J(H!K) | J(K!H) | J(K!K) | Σ̇ = Δμ·J_F |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 4.79±0.25 | +0.022±0.008 | +0.001±0.002 | +0.006±0.002 | +0.004±0.002 | −0.003±0.002 | 0 |
| 0.5 | 1.21±0.11 | +0.043±0.009 | +0.003±0.002 | +0.011±0.002 | +0.007±0.003 | +0.003±0.003 | 0.021±0.004 |
| 1 | 0.27±0.04 | +0.039±0.007 | +0.002±0.001 | +0.011±0.001 | +0.006±0.003 | +0.003±0.002 | 0.039±0.007 |
| 2 | 0.02±0.00 | +0.038±0.009 | +0.002±0.002 | +0.011±0.002 | +0.006±0.004 | +0.002±0.002 | 0.076±0.018 |
| 4 | 14.64±11.71 | +9.13±7.23 | +1.53±1.21 | +1.52±1.20 | +1.53±1.21 | +1.51±1.20 | 36.5±28.9 |

At moderate drive the flask carries a small positive turnover current while the equilibrium-ish occupancy compresses `H` toward zero; at `Δμ = 4` the trajectory flips into a runaway `H + !H ⇌ 2H + 2!H` amplification regime with order-of-magnitude currents and seed-to-seed variance. `Σ̇ = 0` at `Δμ = 0` and strictly positive under drive, as required.

## Knockouts and nucleation — the reachability law

In the irreversible flask ([note 06](06-closed-box-mell-flask.md)), dissolving all `H` was lethal because `K + !H → I` was one-way. Reversibility changes the answer in a precise way, and the tested law is sharper than the naive guess:

- **`K` knockout**: regrows through `H + !K → 2K + 2!K` and through `I → K + !K`.
- **`H` knockout is *not* absorbing under a chemostat.** The reverse of `H + !K → 2K + 2!K` is `2K + 2!K + 3W → H + !K + 3F`, which needs **no `H` at all** — a thermal/work-powered un-contraction re-nucleates `H` from `{K, !K}` alone. Measured: `n_H = 1` after 185 jumps at `Δμ = 1`.
- **Deleting `{H, !K}` does *not* block `H` either.** `I → K + !K` (reverse of `K + !K → I`, needs only one `I` and bath) re-seeds `!K`, then the `2K + 2!K` un-contraction fires. Similarly `{H, K}`, `{H, !H}`, `{H, !H, !K}` all fail: `!H` and `!K` each nucleate from a lone `I` (`I → K + !H`, `I → K + !K`), and `I` itself nucleates from any molecule (`X → X + I`, reverse of `I + X → X`).
- **The real law**: under a work reservoir, *any nonempty support regenerates the whole five-species organisation* — the nucleation chain `X → X+I`, `I → K+!K`, `I → K+!H`, `2K+2!K+3W → H+!K+3F` closes over everything. Verified to the extreme: a **single `!K` molecule** (`[0,0,0,0,1]`, `Δμ = 2`) regenerated all five species, ending at `[1,29,60,4,27]`.
- **The closed box keeps one real trap.** `H`-regrowth costs 3 units of work: with `F + W = 6` and `W = 0`, the `n_H = 0` region is absorbing for `H` (no forward `H`-channel can create `W`, no reverse can fire without it) — the irreversible lethality survives as a *work shortage*, not a topological one. The same knockout with `W = 6` stored nucleates `H` with no chemostat. Closed-box `(n, F)` sectors are therefore **not** irreducible: they split on whether the stored-waste reserve can still pay `3W`.

So microscopic reversibility converts "which species can ever come back" into a statement about the work ledger: topology never permanently kills a species except the empty soup; only the inability to spend `3W` keeps `H` dead.
