# A six-fuel period in a closed-box MELL flask

Starting from one each of `H K I !H !K`, six directed collisions restore those five counts and all nine structural inventories. The period converts **6 F to 6 W**. Run `cargo run --release -- mell` to reproduce the channel checks, perturbations, and 10,000 random encounters below. A trailing integer sets the number of encounters.

## The nine reactive channels

| Operator | H | K | I | !H | !K |
|---|---|---|---|---|---|
| H | inert | inert | inert | 2 H + 2 !H | 2 K + 2 !K |
| K | inert | inert | inert | I | I |
| I | H | K | I | !H | !K |
| !H | inert | inert | inert | inert | inert |
| !K | inert | inert | inert | inert | inert |

`H` proves `∀a. !a ⊸ (a ⊗ (a ⊗ (!a ⊗ !a)))`. Its three binary contractions feed four axiom links. Two branches pass through dereliction. The other two carry generalized identities at `!a`. Three tensors assemble the result and one par closes the function. `K` proves `∀a b. !a ⊸ (b ⊸ b)` by weakening the input. `I` proves `∀b. b ⊸ b`.

The six calls, in order, are `H !H`, `H !K`, `K !H`, `K !K`, `I I`, `I I`. Each of the first two fires three box contractions. Dissolving every K returns its cells to the bath, and the next `H !K` produces two K. Dissolving every H leaves a four-species set closed under all sixteen remaining directed pairs. Only H can open the stored !H. One surviving H can recover to two. At zero fuel `H !H` rolls back and `K !H` still produces I.

## Where the 54 steps of H !H go

| Event | Firings | Graph effect |
|---|---:|---|
| CALL, MP | 1 each | Build the dual application tensor and result identity, cut it against the operator, then cut corresponding premises |
| AX | 5 | Splice the result identity and the four argument branches |
| Box/contract | 3 | Each draws one fuel, makes two shells, and places one copier on their payload |
| Copier through a logical link | 27 | Three passes through H, each copying three contractions, two derelictions, three tensors and one par |
| Copier pair across an axiom | 12 | Two copiers meet at each of H’s four axiom links on every pass |
| Box/derelict | 2 | Move the cut into each opened shell |
| CLEAVE | 3 | Release the four independent products |

**Read-back.** Every logical wire connects an output to an input of the same interned type. The two cut inputs have dual types. MP preserves the left and right dual pairs. AX substitutes the identity's other end, and box/derelict exposes dual payload premises. At a copier frontier, branch `j` denotes the partial copy destined for shell `j`. Crossing a link puts premise `i` of copy `j` on branch `j` of premise copier `i`. At an axiom, joining equal branch indices completes a separate dual axiom in each copy. Induction down the premise tree accounts for every logical link, including nested promotions and weakenings. Erasure has the same traversal with zero output branches. Closed payloads ensure both ends of each axiom participate. The tests also copy and erase a doubly boxed H.

At admission, a normal graph is an ordered premise tree with paired axiom ends. These pairs are the only possible cross-links. A pair crossing promotion regions witnesses an auxiliary door and fails validation. Admission also checks for a sequent derivation, including valid context splits at tensors. Context search can take exponential time and runs once when an external proof is admitted. At collision, the argument and operator have disjoint variable names. Unification checks both polarities for occurrence and instantiates every axiom and weakening annotation, from which all other port types follow. Each closed product gets its own canonical axiom and variable names in premise order. Species comparison includes the entire wiring. A bridge pass on the normal graph supplies the disconnection guards for recursive root-tensor cleavage.

## Structural reserve and scheduling

Inventory order is `[Cut, Tensor, Par, Box, Derelict, Contract, Weaken, Copier, Eraser]`. Axioms and boundary ports carry zero mass. CALL initially borrows one tensor and one cut. MP needs a second cut before AX can return one. Each row below gives the maximum draw on the initial bath for the implemented last-in-first-out schedule. These are additional cells beyond those already present in the reactants.

| Pair | Microsteps | Peak structural draw | F spent |
|---|---:|---|---:|
| H !H | 54 | 3, 9, 2, 3, 6, 6, 0, 7, 0 | 3 |
| H !K | 27 | 3, 1, 5, 3, 0, 0, 3, 3, 0 | 3 |
| K !H | 17 | 2, 1, 0, 0, 0, 0, 0, 0, 7 | 0 |
| K !K | 8 | 2, 1, 0, 0, 0, 0, 0, 0, 3 | 0 |
| I X | 4 | 2, 1, 0, 0, 0, 0, 0, 0, 0 | 0 |

Each production reserves its net debit. After rewiring, independently counted allocations and removals must satisfy `bath[k] + live[k] = initial[k]` for every kind and preserve `F + W`. A failed collision discards its private graph and provisional bath. For example, six available copiers block `H !H` even with ample fuel. The tests reduce each positive reserve by one in turn and also exhaust fuel partway through copying.

The scheduler finishes a copy or erasure wave before reducing another cut. In a whole-soup arena, independent cuts and individual frontier steps can fire asynchronously. The daughter-shell cuts must wait for their own copy wave to finish so each new contraction receives a complete payload. With sufficient bath, each enabled step can reserve its debit and commit in place. No collision-wide rollback is needed in that execution model. With a scarce shared monomer, the order of reservations can change which reactions finish.

## A seeded stochastic run

The run sampled two distinct molecules in order using SplitMix64 seed `0x4d454c4c`. It started with 256 free monomers of each structural kind and ample fuel. All reactions used the same port reducer as the six-call period.

| Encounters | H | K | I | !H | !K | F | W |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 128 | 128 | 128 | 128 | 128 | 30000 | 0 |
| 2000 | 112 | 125 | 56 | 113 | 124 | 29484 | 516 |
| 4000 | 134 | 120 | 60 | 130 | 124 | 28872 | 1128 |
| 6000 | 171 | 114 | 45 | 161 | 124 | 28233 | 1767 |
| 8000 | 170 | 137 | 69 | 169 | 138 | 27594 | 2406 |
| 10000 | 145 | 165 | 78 | 155 | 155 | 26979 | 3021 |

| Committed reactions by operator | H | K | I | !H | !K |
|---|---:|---:|---:|---:|---:|
| H | 0 | 0 | 0 | 512 | 495 |
| K | 0 | 0 | 0 | 485 | 468 |
| I | 221 | 223 | 127 | 227 | 205 |
| !H, !K (each) | 0 | 0 | 0 | 0 | 0 |

Of 10,000 encounters, 2,963 committed, 6,996 were inert and 41 rolled back for lack of a structural monomer. The 1,007 committed H calls account for all 3,021 waste tokens. The final structural bath was `[256, 124, 134, 202, 168, 124, 192, 256, 256]`. All five seeded species persisted through this trajectory.
