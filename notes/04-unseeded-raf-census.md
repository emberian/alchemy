# What the unseeded combinators make

The four-symbol chemistry can copy a molecule carrying open δ channels under strict polarity. Both inputs to the smallest example below have three cells. A different question has a negative answer on the same input universe: every committed collision between species of at most three cells strictly decreases a positive integer potential, when products larger than three cells are left out of the count. A set can reproduce the *names* of its members while losing the molecules needed for the next round.

## Species and ordered reactions

A species is a connected, reduced, one-root package with ordered auxiliary ports, quotiented by rooted port-preserving isomorphism. Let \(N_n\) count all such graphs before root cleavage. The application operator and argument come from the non-cleavable census. Products can have any size the reducer reaches. An abort contributes no reaction.

| Cells | All reduced graphs | Separable γ₁ roots | Input species |
|---:|---:|---:|---:|
| 1 | 4 | 0 | 4 |
| 2 | 0 | 0 | 0 |
| 3 | 462 | 16 | 446 |
| 4 | 0 | 0 | 0 |
| 5 | 170,928 | 3,696 | 167,232 |

Every principal path ends at the cap. Following principal edges backwards therefore gives a unique ordered tree. For \(b\) binary cells there are \(C_b\) plane binary trees, with \(C_b\) the Catalan number. Choose \(e\) of the \(b+1\) leaves for erasers, match the remaining exposed auxiliaries in pairs and colour each binary node independently. The number at \(n=b+e\) is the sum of

\[
 C_b {b+1\choose e} (b-e)!!\,3^b
\]

over feasible \(b,e\) with \(b+1-e\) even, taking \((-1)!!=1\). This also gives odd-cell parity. The ordered subtrees of a separable tensor contribute \(\sum_{i+j=n-1}N_iN_j\) graphs. In particular, the five-cell subtraction uses **462** three-cell graphs, since a child can itself cleave. The tree enumerator agrees graph for graph with the original port matcher through three cells with cleavage filtering both enabled and disabled. The timed release enumeration generated and checked the uniqueness of all 167,682 input species in 0.277 s.

An ID is the zero-based index in size order, then canonical package order. The monomers 0, 1, 2 and 3 are \(I,R_{γ_1},R_δ,E\). The 450-species and 167,682-species tables use the same IDs for their shared inputs. Distinct slots may carry identical molecules, so the diagonal belongs to each table. There are **202,500** and **28,117,253,124** ordered input pairs respectively.

The tabulated experiment uses the production refund-first FIFO schedule, recursive cleavage and a transaction limit of 64 local interactions. The ample reset bath is \([65,65,65,65]\). APP borrows one γ₀ and each subsequent step can borrow at most one of each kind, so this bath funds every trace within the limit. The bounded reset bath is \([1,1,1,1]\). A committed ample trace is available there precisely when its componentwise peak borrowing fits. A bath shortage rolls back the entire collision. The soup experiments below carry the actual remaining bath between collisions.

| Inputs | Rules | Bath | Committed pairs | More open δ cells | More packages carrying open δ | More than two products |
|---|---|---|---:|---:|---:|---:|
| ≤3 | Strict | Ample | 67,068 | 2,432 | 88 | 0 |
| ≤3 | Strict | Bounded | 36,361 | 568 | 0 | 0 |
| ≤3 | Full | Ample | 131,712 | 13,983 | 1,639 | 0 |
| ≤3 | Full | Bounded | 39,229 | 938 | 22 | 0 |

The two open-channel columns compare the *sum* over all products with the sum over both consumed packages. A δ is open exactly when its two auxiliaries are not paired to each other. A molecule with several open δ cells counts once in the package column.

## A strict-polarity counterexample

Species 22 is \(γ_0(γ_0(x,y),γ_1(x,y))\). Its inner γ₀ can copy a pure-δ template. Species 426 is the ordered tree \(δ(δ(x,δ(y,y)),x)\), whose root and left child have open auxiliaries. The actual channel is

\[
  22+426\longrightarrow 426+426 .
\]

It takes six interactions. The peak draw is \([1,0,3,0]\), and the final bath change is \([+2,+1,-3,0]\). The number of open δ cells goes from two to four and the number of packages carrying them goes from one to two. The γ₁ tensor cleaves at the end. The fan has no γ₁ in its template to commute past. The copier itself is consumed.

The same wiring explains a family of counterexamples. Against an all-δ tree with \(b\) cells, the γ₀ fan crosses each δ once. At each of the \((b+1)/2\) paired wire ends, two residual γ₀ fans annihilate. The outer γ₁ then separates the two copies. Any open δ in the template is present in both daughters. For \(b=3\) the initial application annihilation, three commutations and two residual annihilations give the six observed steps.

Even the bounded bath admits \(7+296\to42308\) under strict polarity. The mixed γ₀/δ argument has one open δ and the five-cell product has two. This reaction takes three steps with peak \([1,0,1,0]\). The number of open-channel *packages* stays at one.

## Food generation and stoichiometric regeneration

For the catalytic relation, designate the operator as catalyst and retain **both** inputs in the reactant multiset. Designating the argument gives the same RAFs. For any food-generated reaction its designated catalyst is already reachable. Thus forward closure from the food, with all enabled ordered channels, computes the Hordijk–Steel maxRAF exactly here. Every nonempty RAF contains a first food-only reaction and each such singleton is itself RAF. This gives **all** irrRAFs. Products outside the census can be terminal species and never become new input rows. [Hordijk and Steel, *Detecting autocatalytic, self-sustaining sets in chemical reaction systems*](https://doi.org/10.1016/j.jtbi.2003.11.020)

| Food | Rules | Bath | Reachable input species | maxRAF reactions | irrRAFs |
|---|---|---|---:|---:|---:|
| Empty | Both | Both | 0 | 0 | 0 |
| Four monomers | Strict | Ample | 4 | 12 | 12 singletons |
| Four monomers | Full | Ample | 4 | 16 | 16 singletons |
| Four monomers | Either | Bounded | 4 | 5 | 5 singletons |

These counts apply to the entire ≤5 atlas. The food generates no larger package. In the strict ample bath all four arguments work for operators 0, 2 and 3. In the full ample bath all sixteen channels work. The bounded channels are \((0,0),(0,1),(0,2),(0,3),(3,3)\). Food generation ignores multiplicity. In particular \(E+E\to E\) is a singleton RAF with food and loses one molecule per firing. With empty food, every reaction lacks a starting pair. A closed organisation already present in a flask is a separate mathematical question.

For a species set \(S\), require every product of every committed internal collision to lie in \(S\), then require every member to occur among those products. These are the supports with \(S\circ S=S\). For consumptive regeneration, build the integer matrix \(N_{sr}=\#s_{\rm out}-\#s_{\rm in}\). A supporting flux must use every species as a reactant and satisfy \(v\ge0, Nv\ge0\). A positive component of \(Nv\) measures amplification. The one- and two-species search computes positive circuits of \([N\mid-I]\) exactly. Circuits have at most three columns in dimension two. Summing their integer generators tests every attainable support and checks the balance directly.

| ≤3 rules and bath | Singletons with support equality | Two-species sets with support equality | Regenerating fluxes on those supports |
|---|---:|---:|---:|
| Strict, ample | 75 | 2,534 | 0 |
| Strict, bounded | 18 | 517 | 0 |
| Full, ample | 292 | 23,785 | 0 |
| Full, bounded | 44 | 1,157 | 0 |

There is also a linear ranking for the whole ≤3 universe. The statement is this. Species are the 450 flask packages with one or three cells, the four monomer packages included. Monomers in the bath are a reservoir and are not species. A reaction is one committed ordered collision \(a+b\) of the production reducer (`ScratchArena::collide_packages`), started from a freshly reset bath with a 64-step limit. Its column in \(N\) has \(-1\) at each input and \(+1\) at each product that lies in the universe. Products with more than three cells are dropped from the column. For each of the four rule and bath settings there is an integer vector \(w\) with every \(w_s\ge 2\) such that every committed collision satisfies
\[
 w_a+w_b-\sum_{p\text{ in the universe}}m_p w_p\ \ge 1 .
\]
If \(v\ge0\) is a nonzero flux, then \(w\cdot Nv\le-\sum_r v_r<0\), while \(Nv\ge0\) and \(w>0\) would give \(w\cdot Nv\ge0\). Hence no nonzero flux on any subset of these channels has \(Nv\ge0\).

The weights are found by an integer perceptron on the two-to-two channels and then shifted. `raf small 64 DIR` asserts the inequality on every committed edge and writes the weights to `DIR/weights-{strict,full}-{ample,bounded}.tsv`. The four files are stored in [`experiments/raf-lyapunov/`](../experiments/raf-lyapunov/). [`check.py`](../experiments/raf-lyapunov/check.py) there shares no code with the search. It replays the weights against the separately exported `raf table 3` and its output is in [`check-output.txt`](../experiments/raf-lyapunov/check-output.txt).

| Rules, bath | Committed collisions | With 0 / 1 / 2 products in the universe | Weights | Minimum drop |
|---|---:|---:|---:|---:|
| Strict, ample | 67,068 | 39,686 / 22,854 / 4,528 | 2–6 | 1 |
| Strict, bounded | 36,361 | 24,460 / 7,933 / 3,968 | 2–5 | 1 |
| Full, ample | 131,712 | 69,686 / 53,973 / 8,053 | 3–8 | 1 |
| Full, bounded | 39,229 | 25,524 / 9,625 / 4,080 | 2–5 | 1 |

Most of this is package counting. Every collision consumes two packages and none returns more than two, so the constant weight already drops on every collision with fewer than two products in the universe. That covers 93 to 94 per cent of the ample tables and 89 to 90 per cent of the bounded ones. The ranking adds the two-to-two channels: they admit no cycle, and in particular no collision returns both of its inputs. Between 434 and 436 of the 450 species share one weight in three of the settings, and 395 in the fourth. The perceptron needed 11, 6, 35 and 7 updates. A tight edge is the duplication \(22+429\to429+429\) with weights \(5+4\to4+4\): the copier is consumed and no channel in the universe makes it again.

The result is about the universe closed by truncation. A stochastic flask that feeds a five- or seven-cell product back as a reactant has left it, and nothing here bounds what such products do. Repeating the three-cell table at 4,096 steps with an ample bath of 4,097 per kind (`raf small 4096 DIR`) gave the same counts and the same four weight vectors.

Through five cells, the exact two-species circuit search also tested all **670,718** monomer–partner doubletons, plus every pair suggested by a homocollision producing a distinct in-range partner. Such a partner is forced if a doubleton containing the reactant is closed at the probe bath. The union contains 678,417 candidate pairs under strict rules and 692,639 under full commutation. No candidate has both all-pairs closure and a regenerating flux in either bath. Doubletons with two larger species whose homocollisions impose no partner, and larger organisations, remain outside this two-species search.

The diagonal check probes all 167,682 homocollisions through five cells. No committed channel returns even two copies of the common input. At 4,096 steps and a reset bath of 4,097 per kind the strict table has 47,286 diagonal commits and 654 step-limit aborts. The full table has 155,293 commits and 2,160 step-limit aborts. The same counts hold at 64 steps. Hence seven cells is a lower bound for a direct homocollision amplifier under the tested transaction policies. The 29-cell construction supplies a full-commutation upper bound for \(2R\to3R+\text{byproducts}\). Step-limit aborts leave the unrestricted normalization question open.

## A third constructor

Write \(C_f=γ_0(f(x,y),γ_1(x,y))\). Add γ₂, commute it with δ, keep γ₀/γ₁ and γ₀/γ₂ clashes, and toggle γ₁/γ₂. With \(M=γ_1(δ(x,y),δ(x,y))\), the off setting aborts. The on setting gives \(C_{γ_2}+M\to2M\) in six steps with peak \([1,1,2,0,3]\), ordered \((γ_0,γ_1,δ,ε,γ_2)\). The reducer compares the complete rooted wiring of both daughters with the input. Here the fan crosses both the γ₁ shell and its open δ cells.

One further rule changes stoichiometry. Define the five-cell triplicator
\[
 T_f=γ_0\big(f(f(x,y),z),\ γ_1(γ_1(x,y),z)\big).
\]
For \(P=T_δ\) and \(Q=T_{γ_2}\), the permitted γ₂/γ₁ setting already gives \(P+Q\to3Q\). The reverse channel clashes at γ₂/γ₀. Allowing precisely this additional commutation gives \(Q+P\to3P\) as well. Both cross channels take 17 steps and two cleavages. Their respective peaks are \([1,4,5,0,4]\) and \([1,4,4,0,5]\). One firing in each direction has integer net production \((+1P,+1Q)\). Both homocollisions in the extended table make a single 17-cell product outside the set. This establishes a selective two-channel amplifying core and identifies the necessary extra edge **for this construction**. It leaves the global minimum over modified rule tables undetermined.

## Unseeded finite flasks

Each initial flask contains one copy of every one-cell species and 32 distinct, uniformly sampled species from each larger included size. The minus-ε variant removes the bare eraser after drawing the same sample. Erasers inside larger molecules and eraser monomers in the bath remain available. SplitMix64 seeds 0–9 draw each sample. The collision generator uses seed \(65536+s\). Initial populations are 36/35 or 68/67, with a conserved bath of 64 monomers of each kind. Every product, including one above five cells, re-enters the flask. The reducer allows 4,096 steps per collision.

All 80 runs reached an absorbing population. Absorption was certified by trying every available ordered species pair at the final bath, respecting slot multiplicity and comparing the complete resulting multiset and bath. The check runs after batches of 1,000 draws and immediately after the vessel falls below two molecules. Wall times below use Rust's `Instant`, including initialization of each flask and its absorption checks.

| Sizes | Rules | Initial bare E | Final molecule counts, seeds 0–9 | Runs ending in bare E alone | Wall time per run (ms) |
|---|---|---|---|---:|---:|
| 1–3 | Strict | Yes | 10, 6, 3, 5, 4, 16, 1, 7, 3, 1 | 1 | 0.213–9.432 |
| 1–3 | Strict | No | 9, 1, 9, 8, 1, 4, 1, 7, 9, 2 | 0 | 0.182–24.018 |
| 1–3 | Full | Yes | 3, 1, 1, 3, 1, 2, 1, 2, 3, 4 | 1 | 0.378–44.104 |
| 1–3 | Full | No | 1, 1, 1, 5, 2, 4, 2, 1, 1, 3 | 0 | 0.814–73.235 |
| 1–5 | Strict | Yes | 6, 5, 12, 4, 1, 5, 6, 5, 15, 1 | 1 | 0.708–38.691 |
| 1–5 | Strict | No | 15, 16, 2, 19, 1, 14, 1, 7, 19, 10 | 0 | 0.563–55.091 |
| 1–5 | Full | Yes | 2, 7, 3, 3, 1, 1, 2, 2, 1, 3 | 0 | 1.852–87.929 |
| 1–5 | Full | No | 1, 1, 1, 4, 8, 4, 3, 4, 3, 3 | 0 | 2.279–36.508 |

Three of the forty initially ε-containing flasks ended in bare ε. Other endpoints included solitary aggregates and mutually inert mixtures. These frequencies describe the specified stratified initial distribution and finite bath.

## Reproduction and file formats

The commands below run from the repository root on Linux. For a long run, the shell PID is also the PID of the command it executes.

```sh
systemd-run --user --scope --expand-environment=no -p MemoryMax=16G \
  bash -c 'echo $$ > sweep.pid
  export PATH="$HOME/.cargo/bin:$PATH"
  exec cargo run --release -- raf sweep 5 16' > sweep.log 2>&1
```

| Arguments after `alchemy raf` | Result |
|---|---|
| `census` | Raw, cleavable and physical species counts for each size |
| `catalog 5` | One line per species with ID, size, open δ count and one packed word per node |
| `codes 5 FIRST END` | Byte projection for an interval of operator IDs, argument varying fastest |
| `table 3` | Complete ordered three-cell atlas, including aborts, full product incidence, working capital and the bounded-bath projection |
| `table 5 FIRST END [STEPS]` | The same atlas for a half-open interval of five-cell-universe operator IDs |
| `pair 22 426 strict 1,0,3,0` | Replay the counterexample with exactly its peak capital |
| `sweep 5 THREADS [FIRST END]` | Sum both rule tables and bath projections over an interval of uncoloured operator **shape** IDs |
| `food`, `small [STEPS [DIR]]`, `core5`, `diagonal 4096` | Food RAFs, three-cell integer rankings (weights written to `DIR` when given), targeted five-cell supports, and the complete diagonal |
| `gamma2` | Toggle constructor commutations and check the daughter graphs |
| `soups 4096` | Print every endpoint including multiplicities, canonical species identities, attempts, commits and wall time |

In the TSV, `S` declares a species ID. `R` gives operator, argument, rule switch, steps, peak bath vector, bounded-bath availability and ordered daughter IDs. Repeated IDs retain multiplicity. `A` gives a transactional abort reason in the ample bath. External product IDs are local to each export shard and resolve through its `S` declarations. In the packed catalog the high byte is the zero-based bath index. The low three bytes give the opposite port for slots 0, 1 and 2. The virtual cap at node 0's principal and unused eraser auxiliaries are encoded as zero.

The shape sweep groups canonical port incidence tables with identical eraser positions. The remaining input variables range over the three binary colours, with separable input roots excluding γ₁. A branch splits its finite colour domain only when the next active-pair equality or cleavage decision differs. All members of a terminal domain have the same rewiring and cleavage pattern. The recorded sequence of debits and refunds gives the bath projection. A successful full trace survives strict polarity precisely when each binary commutation includes δ. In the original four-symbol alphabet this is equivalent to checking every forbidden γ₀/γ₁ encounter. Summing domain cardinalities includes every ordered coloured pair. The ordinary `table` and `pair` entry points call the production `ScratchArena` directly.
