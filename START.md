# Start

## The first hard problem

Find and read Fontana's 1995 ECAL paper on the linear-logic chemistry and write down its reaction rule exactly. Then decide what is conserved: the Carbon reader's point is that untyped application duplicates and erases for free, so nothing has mass; interaction nets with duplication paid for from a finite bath would.

## Starting notes

A flask of well-typed terms where collision is application and the product is a normal form; and, next to it,
a fast evaluator for cubical terms.

**From the catalogues:** `crawl/04` finds 28 (typed AlChemy), 27 (the soup), 38 (homotopy groups by running the
proof); `crawl/03` finds 52 and 69 (Fontana's reactor, Futamura by collision); `crawl/12` find 32 (chemlambda);
`crawl/11` find 65 (non-deterministic interaction nets); `crawl/42` and `crawl/62` when they land.

**On this machine:** `~/dev/obend/lean/Obend/Hardware/Hvm/{Inet,Net,Model,Lower}.lean`,
`HvmStrongConfluence.lean` (strong confluence proved), `hardware/hvm/*.hvm`, the `obend-emit-hvm` executable;
`Core/Cubical2LTT.lean`; `~/dev/stella` (stellar resolution engine, Rust, stalled May).

**First hard problem (flask):** which typed calculus. Fontana and Buss pointed at a typed level and did not
build it. Simple types make most collisions inert; dependent types make "does this application type-check" an
expensive reaction condition. The choice decides whether anything self-maintaining appears.

**First hard problem (normaliser):** Brunerie's number is a closed cubical term whose normal form is ±2; it
resisted evaluation for years. Treating the evaluator as a database engine (sharing, memoised compositions,
parallel reduction) is the untried approach.

**Added from `crawl/42-claude-proofs-that-run.md` (60 finds, quotes from the HoTT, types, FOM, proof-theory,
Agda and Coq lists):** find 1, the proof-net reactor: Fontana's own 1995 linear-logic successor to AlChemy,
presented at ECAL and never shipped, a flask of proof nets where collision is cut. Finds 3, 9, 25: the
bookkeeping "oracle" for full optimal reduction, then Brunerie's 2016 term, which Mörtberg said in 2022 they
still could not reduce. Find 21: interaction combinators as a fabric of identical cells with no program
counter, reopening Peyton Jones's 1990 verdict on graph-reduction hardware. Finds 18–19: every small lambda
term at once, the lambda busy beaver and the universal distribution as a table. Find 8: transcendental syntax
and stellar resolution, where one person understands the only implementation (see `~/dev/stella`). Also 13
(Kreisel's unwinding by machine, starting from Solovay's unanswered 2006 question on the Skewes bound), 37
(run Krivine's realizers for choice and forcing), 34 (Taranovsky's 2012 ordinal notation, never confirmed or
refuted), 14 (Sazonov's infeasible cut-free proofs as sharing graphs).
