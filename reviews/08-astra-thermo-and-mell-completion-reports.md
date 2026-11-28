# GPT-6.2 Astra completion reports: reversible thermodynamics and closed-box MELL

The final messages of two GPT-6.2 Astra (Codex) worker runs from wave two, copied verbatim from the supervising session's scratch directory on 2026-11-28. Links inside them point at the temporary worktrees the workers used (`/tmp/alchemy-wt-thermo`, `/tmp/alchemy-wt-mell`); the same files are now [`src/thermo.rs`](../src/thermo.rs), [`notes/05-reversible-whole-soup-thermodynamics.md`](../notes/05-reversible-whole-soup-thermodynamics.md), [`src/mell.rs`](../src/mell.rs) and [`notes/06-closed-box-mell-flask.md`](../notes/06-closed-box-mell-flask.md) on `dev`. The branches they name (`astra/thermo-soup`, `astra/closed-box-mell`) were merged and then deleted by the session.

## Thermo worker (`astra/thermo-soup`, final commit 8c125c3)

Implemented both reversible Gillespie engines and pushed `astra/thermo-soup` at `8c125c3`. All **18 release tests passed** on a build box, including exact detailed-balance checks. The worktree is clean. [Implementation](/tmp/alchemy-wt-thermo/src/thermo.rs) · [Derivations, measurements, and reproduction commands](/tmp/alchemy-wt-thermo/notes/05-reversible-whole-soup-thermodynamics.md)

| Experiment | Result |
|---|---|
| Closed Figure 7 vessel | At \(K=1\), one million proof nets gave water fraction **0.249940 ± 0.000071**, against 0.25 exact. In the four-molecule vessel, increasing the run from 10,000 to one million jumps reduced the 24-state occupation error about tenfold. |
| Driven Figure 7 vessel | At \(\Delta\mu/T=4\), directional fluxes gave entropy production **10.0700 ± 0.0189**, against **10.0708** analytically. |
| Tar dissolution | The forward-only fixture had zero enabled events. **All 64 thermal trajectories** returned both original tagged tar cells to the bath. A constructive test opens the cycle through COANNI and UNAPP. |
| Driven combinator soup | Activated APP current rose from **0.0022 ± 0.0075** at equilibrium to **0.0527 ± 0.0129** under drive. The fraction of live mass in 5–16-cell components rose from **54.0% to 82.4%**. |
| Whole-soup scale | Four runs started with **1,000,000 live cells** and reached **1,480,371 ± 133** after 250,000 local events each. Peak RSS was **275.4 MiB** under the 16 GiB scope. |

The reported uncertainties are sample standard deviations across seeds. The million-cell graph run measures transient growth and capacity. The smaller vessels supply the equilibrium and steady-state measurements.

Two modeling choices affect the balance equations. Figure 7 uses the actual change in η count, so a cut producing two waters has rate ratio \(K^2\). The port graph retains bare wires and every closed component containing cells, and assigns unit weight to empty scalar loops. The activated bath uses the ideal fast-exchange limit to hold its activity ratio fixed.

## Closed-box MELL worker (`astra/closed-box-mell`, final commit 4ee2dd9)

Implemented the closed-box rank-1 MELL reactor on `astra/closed-box-mell`, committed through `4ee2dd9`. Run `cargo run --release -- mell` to replay the experiments.

All 25 ordered pairs matched the specified chemistry. `H + !H` produced `2 H + 2 !H` in 54 local steps, including nine copier steps through contraction nodes. The six-collision period restored all five populations and all nine structural inventories exactly, converting **6 F to 6 W**.

The seeded 10,000-encounter run committed 2,963 reactions, recorded 6,996 inert encounters and rolled back 41 structural shortages. All five species persisted. Axiom links are massless, and the scheduler finishes each copy wave before its daughter shells react. The trajectory, reaction counts and measured reserves are in the [flask notes](/tmp/alchemy-wt-mell/notes/06-closed-box-mell-flask.md).

All 15 tests passed with compiler warnings treated as errors, including nested-box copying and erasure, knockout recovery, partial-fuel rollback, open-box rejection and the occurs check. The worktree is clean and `/tmp/mell-target` was removed.
