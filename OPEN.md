# Open

The hard things that remain. A milestone counts only if it closes or narrows one of these.

1. **Finish `fibContrHopfThree test0To4` in axis orders `ijk` and `jik`.** Unpatched cubicaltt needs more
   than 20 GB for each. Memoising Kan operations on keys up to renaming hits but does not help, because the
   intermediate problems are mostly distinct ([results](experiments/cubicaltt-sharing/canon/RESULTS.md)).
   Not yet known: whether either order finishes at all with enough memory; where the blow-up between the
   four easy orders and these two comes from; whether interned readback lowers their peak (runs stopped
   early). The memoising evaluator on `wip/cubicaltt-canon-memo` has never produced a normal form to
   compare with upstream.
2. **Unseeded emergence of a self-maintaining organisation** in the conserved, reversible chemistry, with
   no hand-seeded replicator. Not attempted in wave three. All 80 well-mixed unseeded runs froze; no
   compartment or typed-port run exists.
3. **A closure statement in Lean over the port-graph reactor**: that a set of species is closed under
   reaction and every member is regenerated. The Lean file has rule-level conservation on `PortArena`
   and nothing about organisations; it is not linked to the Rust that runs.
4. **Danos–Regnier preservation by `fig7SpliceHead`** for arbitrary proof nets. Only identity nets are done.
5. **A reversible whole-soup typed MELL reactor.** `mell_thermo.rs` is a five-species population model.
6. **Re-run the wave-two numbers** (thermodynamics, MELL period, census) from a clean checkout; wave three
   re-ran only the Lean check, the `mell_thermo` tests and the 3-cell ranking.
