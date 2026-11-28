# From `04-claude-sf-and-untouched`

Collected 2026-11-27. See the note in README.md on what is reliable here.

### 27. Open-ended evolution, the promise Tierra made
Tom Ray's 1991 soup of self-copying machine code produced parasites, hyper-parasites and social cheaters in a night, then stopped inventing.
- **Source.** `comp.ai.alife::3grqvn$2kq@dscomsa.desy.de`, Hendrik Tiedemann, 1995-02-02, in an 8,000-word post on von Neumann's theory and life: "In computer ecosystems a l'a Tierra (T.S.Ray) the fitneslandscape is determined exclusively by the interaction of the competing sras." (sras: self-reproducing automata.)
- **Why not then.** Every system since (Avida, Network Tierra, Geb, Chromaria) plateaus. The field's own list of open problems has carried "demonstrate open-ended evolution" since 2000.
- **What changed.** In 2024 spontaneous self-replicators were reported arising from random programs in several minimal languages; soups of 10^9 programs fit on a GPU; and one can now ask formal questions of the survivors.
- **The crack.** A soup whose instruction set and physics are a Lean definition, run at 10^9 organisms, with a swarm of agents doing the natural history: classifying every lineage, proving what each program does, and flagging the first appearance of each new mechanism. The check is a count of distinct proved mechanisms as a function of time, and whether it flattens.
- **Opens.** Either the first unbounded run, or a theorem-shaped reason for the plateau. Both are publishable and both feed 1.

---

### 28. Typed AlChemy
Fontana and Buss (1994): a flask of lambda terms where collision is application and the products are normal forms. Self-maintaining organisations appear. Their later papers point at a typed version as the next level, and it was never run at scale.
- **Source.** HN 9907665 (2015-07-18): "the ALCHEMY of Fontana and Buss, which is also based on lambda calculus, with the main difference being that in ALCHEMY application is a chemical reaction and abstraction is a reactive site".
- **Why not then.** 1990s workstations ran 10^3 molecules. The typed calculus that would act as a chemistry's conservation law and shape selectivity was never built; Fontana moved to systems biology.
- **What changed.** Dependent type theory is this person's home ground, and normalisation at scale is a GPU kernel problem.
- **The crack.** A flask of 10^8 well-typed terms in a small dependent calculus, where a reaction happens only if the application type-checks. Organisations are then sub-theories closed under their own operations. The check: extract the grammar of a stable organisation and prove its closure, then perturb it and watch it repair.
- **Opens.** An origin-of-life model in which the survivors are, literally, consistent theories; a bridge between 13 and 27.

---

### 38. Homotopy groups of spheres by running the proof
- **Source.** mathoverflow.net/questions/112097#answer-112341 (2012-11-14): "Computing homotopy groups of spheres has been reduced in several different ways down to a finite but infeasible computation." HN 17756651 (2018): "The in my circles famous "Brunerie two" comes to mind: This is a proof where we know the answer to be the number 2 ... but aren't quite there yet." It finally normalised in 2022, as −2.
- **Why not then.** Cubical evaluation blew up on the first non-trivial case for seven years.
- **What changed.** One number has now been computed by normalising a synthetic proof. Effective-homology programs (Kenzo) compute further but unverified.
- **The crack.** An evaluator for cubical type theory built like a database engine and lowered to GPU, aimed at the table of π_n(S^k), with each entry a normal form and therefore its own proof. The check: agreement with Toda's 1962 tables, then entries beyond them.
- **Opens.** Proof normalisation as high-performance computing, which nobody has treated as a systems problem.
