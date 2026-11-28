> **Provenance:** Independent Wave 1 audit and 29-cell replicator construction by **GPT-6.2 Astra** (`codex exec`).

# An active replicator in the conserved flask

**Two species suffice.** A 29-cell package $R$ and a one-cell eraser $E$ have the productive collision $R\,R\longrightarrow 3R+E$. Each new $R$ contains an operational duplicator and can participate in the same reaction. The other three ordered collisions return a single $E$. One replication and two catabolic collisions restore the entire initial flask, including all four bath coordinates. The wiring, a finite starting inventory, and the minimality argument are in §2.

Two distinctions matter for this result. The local rules are the **straight annihilations and all three binary commutations in the repository's table**. Also, identical unconstrained normal forms can require different starting baths. In §1 the same collision succeeds with two spare duplicators under one refund-first schedule and stalls under another.

## 1. What the source and the formal statements establish

### An axiom inside the cut region

Take the following two cut-free, unit-free MLL proofs. Subscripts distinguish literal occurrences.

| Molecule | Conclusions in order | Axiom links |
|---|---|---|
| $L$ | $\psi=A_1⅋A_2^\perp$ | $1-2$ |
| $K$ | $\psi^\perp=A_3^\perp\otimes A_4,\ A_5,\ A_6^\perp$ | $3-5,\ 4-6$ |

The par rule applied to one axiom derives $L$. Tensor applied to two separate axioms derives $K$. The extra conclusions on $K$ matter. A tensor $A^\perp\otimes A$ with its own two literals axiom-linked fails switching acyclicity. The note's requirement that every molecule have at least two conclusions also excludes $L$ without logical justification. Even imposing that requirement on the flask would miss the problem. For example, tensor $L$ with the $B$ conclusion of a fresh $B,B^\perp$ axiom. The resulting two-conclusion molecule has the same internal link in its site $(A⅋A^\perp)\otimes B$.

**Orthodox elimination.** Decompose the principal cut into $1-3$ and $2-4$. The alternating path is

$$
5\;\xleftrightarrow{\rm ax}\;3\;\xleftrightarrow{\rm cut}\;1\;
\xleftrightarrow{\rm ax}\;2\;\xleftrightarrow{\rm cut}\;4\;
\xleftrightarrow{\rm ax}\;6 .
$$

The entire product is the axiom $5-6$, proving $\vdash A,A^\perp$. Both surviving endpoints came from the **same** reactant. In general, after decomposing a cut, add the positionwise atomic cut matching to the two old axiom matchings. Suppress the degree-two internal vertices of every path to obtain the new external matching. A closed alternating cycle would survive in a switching of the decomposed cut net, violating acyclicity. Thus correct MLL nets, including correct unit-free MLL with binary MIX, cannot generate that closed atomic component. Exactly $2\ell$ literal occurrences disappear at a site of $\ell$ leaves. This removes exactly $\ell$ axiom links and $2(\ell-1)$ connective links. The structural loss is exactly $3\ell-2$.

**Figure 7.** Every cut leaf in the published drawing has an external partner. The per-position recipe in the note needs two such partners to join. At position 1 of $L$ its proposed external endpoint is position 2, which is itself being detached. Applying the recipe literally does not give two disjoint products. The paper calls Figure 7 an example, describes collecting the two discarded formula regions, and discusses irreversibility under its chosen cut rule in footnote 7. It specifies no new wiring algorithm for this internal-link case. Its displayed example and the orthodox rule are consistent. [Fontana and Buss, §§2.3.2–3 and Appendix C.3.2, especially printed pp. 36–37 and 83–84](https://pure.iiasa.ac.at/id/eprint/4999/7/WP-96-027.pdf)

A precise extension is to return the path-composed orthodox product **and** build the expanded identity on the detached trees. Here the second product has the original par and tensor with links $1-3,\ 2-4$. This replaces the internal $1-2$ link. Both outputs are valid proofs. Together they retain the original multiset of conclusions, every connective count, and the total number of axiom links of each atom. Trying to preserve $1-2$ inside the byproduct would force $3-4$ there as well, leaving a disconnected par proof and an incorrect tensor cycle. Consequently the note's “complement path closes” does not by itself define a valid byproduct. With the explicit expanded-identity extension, cutting against water gives back the other proof up to occurrence renaming and exchange, even when that proof has internal links. The identity matching simply transports its entire wiring. The bound of $N-N_\eta(0)$ changes therefore extends to this **chosen** rule.

Footnote 7's reversal remark also needs a convention about occurrence history if generalized. Take $S=A\otimes A$ with ordered child ports. In a two-conclusion net on $S,S^\perp$, both the straight and the transposed bijections between the leaves are valid MLL proofs. Collide two straight copies on opposite sites. Both outputs are straight identities. Now collide two transposed copies on the same sites. The primary bijection is the composite of two transpositions, hence straight, and the byproduct is straight by construction. The two input multisets were distinct. Even in the all-external fragment, the unlabelled product multiset with ordered formula trees fails to determine its predecessor. This example also realizes a gain of two waters at once. More sharply, with $m=N-N_\eta(0)$ initial non-identities there can be at most $\max(0,m-1)$ changing collisions, since each needs two non-identities before it fires and removes at least one.

### What Lean proves

- `ProofNetMol` stores a list of formulas and a list of natural numbers. `fig7SpliceHead` requires every partner of each head leaf to be at least $\ell$. For the zero-based input tables `[1,0]` and `[2,3,0,1]` above it returns `none`. Reordering the inputs leaves a failing guard. `ValidHeadDual.head_exits` imposes the analogous restriction on the partner in the left-identity lemma. In this example $K$ satisfies the head-exit predicate and $L$ violates it when placed on the dual side. Lean reduces the actual splice to `none` in both orientations. Involution and bounds do not enforce dual literals, absence of fixed points, or switching correctness. For example, head $A^\perp$, tail $[A,B,B^\perp]$, and partners `[1,0,2,3]` satisfy `ValidHeadDual A`.
- `fig7_esterification_exact` calculates the published example. `fig7_eta_left_noop` proves the head-oriented left-identity result under its guards. `StateChangingFig7.react` takes two non-identities, **any** primary product and **any** cut formula, and emits that primary product plus the prescribed water. It never calls `fig7SpliceHead`, checks dual sites, or tests equality of vessel multisets. It can turn two copies of $L$ into an arbitrary primary and water on a fresh $B$, despite neither input having that site. The water-count induction is valid for this abstract relation. To derive the physical theorem, one still needs to map every actual changing splice into it modulo vessel permutations, site exchange, and net isomorphism, including the right-identity case. The relation itself cannot establish conservation of the conclusion multiset or of atom counts. [Lean definitions and example](../lean/Alchemy/Conservation.lean:320) · [Vessel transition](../lean/Alchemy/Conservation.lean:533)
- `StepA` proves charge and gate-asymmetry invariance of its counter updates. `MacroReactionA.cutOn` assumes the postulated count differences, with an arbitrary extra `loopDrop`. It checks conclusion lengths but never checks that the removed formulas were dual or even present. There is no derivation from a graph cut, or from a `StepA` sequence, in this constructor. The decay bound holds for this larger relation. Its slack from loop disposal has no instance on the correct nets above. The note's binary MIX example genuinely can split an underlying connected graph. MIX introduces no weakening rule. Removing a sole terminal tensor of a cut-free unit-free MLL proof is a separate physical cleavage operation justified by its two disjoint premises. Identical local MIX rewrite rules alone settle neither total implementation cost nor a claim about a richer logic with exponentials. [Rule A formalization](../lean/Alchemy/Conservation.lean:175) · [Repository claims](../notes/01-fontana-1995-and-conservation.md:99)
- `port_cell_identity` subtracts two port-partition hypotheses. `BathStep` proves accounting on **vectors**. Two cells of one kind in scratch suffice for its annihilation constructor even if their principal ports never meet. Its rollback assumes inventory equality and has no provenance check. `template_duplication_stoichiometry` equates two state masses without exhibiting a reduction. Take $M=I=\gamma_0(x,x)$ with $w_{pa}=0,w_{aa}=1$ and an empty bath. All its hypotheses hold. The initial `APP` already needs one bath $\gamma_0$, and the first fan commutation needs a spare $\delta$. Conversely its $a_1\le b_1$ is stronger than mere nonnegativity of the final $b_1+1-a_1$. A reachability theorem would additionally need a port-graph reduction and a bound on every prefix debit. [Port and bath statements](../lean/Alchemy/Conservation.lean:613) · [Template theorem](../lean/Alchemy/Conservation.lean:784)

**Kernel check.** The source was being edited concurrently. Under Lean 4.36.0, the snapshot with SHA-256 prefix `0295b911b929` failed in `bathStep_conserves_mass` at lines 715–742. After simplification, some conjuncts are literally `True`. On a private copy, changing the ten occurrences of `first | rfl | omega` to `first | trivial | omega` made the entire file compile. The two `fig7SpliceHead = none` calculations above also checked by `decide`. The proof-script issue is independent of the missing graph-to-counter arguments. [Mass proof](../lean/Alchemy/Conservation.lean:715)

### Two refund-first schedules with different peaks

Use tree notation $k(l,r)$ for a binary cell whose principal faces its parent. Every repeated leaf variable is a single auxiliary-to-auxiliary wire. Take the repository's duplicator and the following five-cell, cut-free template. Distinct occurrences of $I$ have fresh wires.

$$
\Delta=\gamma_0\bigl(\delta(x,y),\gamma_1(x,y)\bigr),\qquad
I=\gamma_0(u,u),\qquad
M=\gamma_0\bigl(I,\underbrace{\gamma_0(I,I)}_{K}\bigr).
$$

After `APP` and the first $\gamma_0$-annihilation, a $\delta$ meets the root of $M$. Crossing any of its five constructors borrows one $\delta$ and one $\gamma_0$. Crossing an $I$ immediately exposes one $\delta\$-annihilation because its auxiliary ports are joined. Crossing the root or $K$ exposes two commutations and no refund. The entries below are cumulative **borrowed duplicators** following each individual rewrite. A negative last entry records the return of the enzyme's own duplicator.

| Order of constructor crossings | Borrowing after crossings and eager refunds | Peak |
|---|---|---:|
| root, left $I$, $K$, its first $I$, its second $I$ | $1,2,0,1,2,0,1,-1$ | 2 |
| root, $K$, its first $I$, its second $I$, left $I$ | $1,2,3,1,2,0,1,-1$ | 3 |

Start the collision with bath $(4,0,2,0)$, ordered $(\gamma_0,\gamma_1,\delta,\epsilon)$. The first schedule returns two copies of $M$ and bath $(0,1,3,0)$. In the second schedule, root and $K$ both fire legally, after which **every** available redex needs a duplicator and the bath has zero. This is an actual deadlock of the resource-guarded transaction. Skipping a blocked queue entry cannot repair it. With one more duplicator both schedules finish with the same products and net exchange. The example also corrects the starvation test in the note. Ending a step at zero is legal. The test is whether the pre-step balance covers the debit.

Even **total** additional live-cell demand can depend on the choice. Take two commuting cuts $g.p-d.p$ and $h.p-f.p$, with $g,h:\gamma_0$ and $d,f:\delta$. Attach $g.1-s.p, g.2-t.p$ for two more duplicators $s,t$. Join $s.1-f.1$ to make one connected net and terminate every unused auxiliary in its own free port. Commuting $g,d$ costs two cells and exposes two duplicator annihilations, refunding four. Commuting $h,f$ costs two and exposes no refund on its own. The two eager schedules have cumulative total demands $(2,0,-2,0)$ and $(2,4,2,0)$. The joining wire ends at an auxiliary of a surviving constructor on the first side, so it introduces no further principal pair. Peaks are 2 and 4. The previous example supplies the stronger flask-specific witness with one-port reagents.

Lafont's diamond applies when disjoint redexes have independently available right-hand sides. A shared finite bath adds a common precondition. Eager refunds are safe to advance past independent debits, but two **debits** expose different future refunds. A fixed tie-break specifies a reproducible chemistry. Existential feasibility means some legal schedule completes. These two choices already disagree on the template above. [Lafont, Proposition 1 and §2.5](https://doi.org/10.1006/inco.1997.2643)

### Two meanings of a circle

Let $b=n_{\gamma_0}+n_{\gamma_1}+n_\delta$, $e=n_\epsilon$, and allow $w_{pp}$ principal–principal wires. Counting endpoints gives

$$
 b+e=2w_{pp}+w_{pa}+F_{\rm prin},\qquad
 2b=w_{pa}+2w_{aa}+F_{\rm aux},\qquad
 b-e=2w_{aa}+F_{\rm aux}-F_{\rm prin}-2w_{pp}.
$$

Here the free-port terms count wires incident on a cell. A free-to-free wire contributes to neither. The note's identity requires $w_{pp}=0$, a weaker condition than Lafont reducedness. [Lafont, §§1.1 and 1.6](https://doi.org/10.1006/inco.1997.2643)

- **Zero cells.** Let equal binary cells $u,v$ share $u.p-v.p$ and $u.1-v.1$, with $u.2,v.2$ wired to distinct free ports. Straight annihilation joins the free ports and closes the first auxiliary wire into a circle with zero endpoints. It refunds both cells. The resulting circle has $w_{aa}=0$ and contributes zero to every term of the identity. Keeping such a circle prevents Lafont reducedness. Quotienting it away preserves cell mass. An endpoint-only representation needs a separate count or event if the distinction is observable.
- **Positive length.** Wire $r.p$ to the free root, $r.1-c.2, r.2-e.p, c.p-c.1$, with $r,c$ binary and $e$ an eraser. This one-port net has no redex. The length-one vicious circle through $c$ is **reachable by undirected traversal from the root**. Here $b-e=2-1=1=2(1)-1$. An annihilation can make precisely that circle. Before firing $u.p-v.p$, attach $u.1-c.p, v.1-c.1$, and attach $u.2,v.2$ to two eraser principals. The other splice exposes a `VOID`. Longer directed principal cycles obey the same count. Dropping cells loses mass unless they are explicitly recycled by a new rule. To recognize reducedness, follow each cell's principal wire toward its parent and detect cycles across **all** cells, after checking for cuts. Comparing root-reachable cells with live cells misses this example and every zero-cell circle.

## 2. Two flask species and a closed turnover cycle

Use $a=\gamma_0,\ b=\gamma_1,\ d=\delta,\ e=\epsilon$. Write $p,1,2$ for the principal and two ordered auxiliaries. Like binary symbols annihilate straight, joining $1$ to $1$ and $2$ to $2$. When $u$ meets a different binary $v$, put a copy $v_i$ at old auxiliary $u.i$ and a copy $u_j$ at old auxiliary $v.j$, with wire $v_i.j-u_j.i$. This fixes the orientation of the square. A binary meeting an eraser puts erasers on its two auxiliaries. An eraser pair vanishes. `APP` has its principal to the operator, auxiliary 1 to the argument, and auxiliary 2 to the new root. Normalize first, then recursively cleave separated root $b$'s. All inputs below are already fully cleaved.

Lafont's original §2.1 has two binary symbols, with **crossed** $\gamma\gamma$ annihilation and straight $\delta\delta$. Section 3.4 discusses the straight variant and a six-symbol directed system. A third binary symbol with the repository's full commutation table is a further choice. The calculation below uses that choice, including $a$-$b$ commutation. The option of declaring that pair a mismatch would abort this replicator. The copying argument from §2.5 applies directly to any binary fan moving through a reduced package that lacks its own label. It follows by commuting through the principal tree, annihilating a pair of fans at each paired leaf wire, and propagating erasers at nullary leaves. [Lafont, §§1.6, 2.1–2.7 and 3.4](https://doi.org/10.1006/inco.1997.2643) · [Repository's microscopic rules](../notes/01-fontana-1995-and-conservation.md:184)

### Complete cell and wire tables

The entire $E$ molecule is one cell of kind $e$, with `E.p — root`. The entire $R$ molecule is the table below. Each column gives the **opposite endpoint** of the indicated port. Edges are intentionally listed from both ends. There is one external endpoint, `root`. A dash denotes the absent auxiliary of an eraser. Names such as `1L` are cell IDs local to a molecule.

```text
cell kind    p        1        2
oL    a      root     oA.p     oB.2
oA    a      oL.1     h.p      oB.p
oB    a      oA.2     qD.p     oL.2
qD    a      oB.1     qF.p     qY.p
qY    a      qD.2     qF.1     qF.2
qF    d      qD.1     qY.1     qY.2
h     a      oA.1     v.1      j.p
j     a      h.2      v.p      k.p
k     a      j.2      f.p      T.p
v     a      j.1      h.1      w.p
w     a      v.2      1A.1     z.1
z     a      g.1      w.2      t.p
t     a      z.2      2A.1     3A.1
f     b      k.1      g.p      l.p
g     b      f.1      z.p      1B.1
l     b      f.2      2B.1     3B.1
T     b      k.2      U.p      V.p
U     b      T.1      1L.p     2L.p
V     b      T.2      3L.p     e.p
e     e      V.2      —        —
1L    a      U.1      1A.p     1B.2
1A    a      1L.1     w.1      1B.p
1B    a      1A.2     g.2      1L.2
2L    a      U.2      2A.p     2B.2
2A    a      2L.1     t.1      2B.p
2B    a      2A.2     l.1      2L.2
3L    a      V.1      3A.p     3B.2
3A    a      3L.1     t.2      3B.p
3B    a      3A.2     l.2      3L.2
```

Following each principal wire toward its parent eventually reaches `oL`. The other wires pair tree leaves. Thus $R$ is connected, has no cut or vicious circle, and has mass $r=(21,6,1,1)$. In particular it has 14 auxiliary–auxiliary wires, since $28-1=2\cdot14-1$.

### Why two copies of $R$ make three

Read `oL,oA,oB` as a three-cell wrapper $W(P,Q)=\lambda x.((x\,P)\,Q)$. Its two payloads are the principal subtrees rooted at `h` and `qD`. Removing only the wrapper isolates these payloads. $P$ is the 23-cell program with counts $(16,6,0,1)$. $Q=a(d(x,y),a(x,y))$ is the three-cell duplicator module with counts $(2,0,1,0)$. Thus $P$ can be copied by $d$, and $Q$ by $b$. The program contains no literal copy of itself. The three inner wrappers initially have wires leading to inputs that will fill their payload slots.

1. Write subscripts $L,R$ for the two input copies. Two wrapper applications reduce $W_L\,W_R$ to $((P_L\,P_R)\,Q_R)\,Q_L$. The three straight annihilations against program cells `h,j,k` deliver $P_R,Q_R,Q_L$ to the three formal inputs. This explains where the executable program obtains its own description.
2. The three `b` cells `f,g,l` distribute $Q_L$ four ways. One copy goes to `z` and three copies go to the second payload slots of wrappers 1, 2, 3. This distribution is possible because $Q$ contains no `b`. At `v` the first supplied duplicator $Q_R$ is applied to $P_R$. Its two-slot result is unpacked at `w`. One $P$ goes to wrapper 1. The other goes to `z`, where the fourth $Q_L$ copy duplicates it again. Cell `t` directs the two resulting $P$'s to wrappers 2 and 3. Both active $d$-fans meet $d$-free programs.
3. Each inner wrapper now encloses precisely $P,Q$, including their original leaf matchings. The normal form is $b(b(R,R),b(R,E))$. The three displayed $b$'s split into disconnected children, so three `CLEAVE` steps give $R+R+R+E$. Each daughter has a working `qF`. The increase from two to three $d$-bearing operators is strict.

There is a short independent check on the reduction length. Copying $P$ twice accounts for 32 $ad$, 12 $bd$, 2 $de$, and 22 $dd$ interactions. $P$ has 11 paired leaf wires. Copying $Q$ three times accounts for 6 $ab$, 3 $bd$, and 6 $bb$ interactions. $Q$ has two paired leaf wires. Finally there are 9 $aa$ annihilations, comprising two wrapper applications, three program arguments, and two activations and two unpackings of $Q$. This totals **92** interactions, plus one `APP` and three cleavages. The same counts and all product wirings were obtained by directly contracting the port table, checking for closed wires, and comparing the resulting ordered trees and leaf matchings.

Lafont's §2.6 offers a more general coding construction. In his Figure 8 the arity-one decoder $D$ is **fixed**, and contains one $\delta$ and $M_4^*$. The number $n$ of encoded duplicators enters the code through its multiplexors. Decoding is plugging a code into a two-free-port principal net. It takes an adaptor to express that as the flask's ordered `APP` on two one-port packages. Section 2.7 also supplies a use for the code in universal translation. Neither result supplies a closed population or a bath budget for that population. The construction above uses only two complementary copyable payloads and accounts for their packaging. [Lafont, pp. 88–90, Figures 8–10](https://doi.org/10.1006/inco.1997.2643)

### All collision channels and a finite bath

Let $e_0=(0,0,0,1)$ denote the eraser's cell vector. The first factor is the operator. Bath increments are final minus initial, including `APP` and all cleavages.

| Collision | Products | Bath increment | Local interactions |
|---|---|---:|---:|
| $R\,R$ | $3R+E$ | $-r-e_0=(-21,-6,-1,-2)$ | 92 |
| $R\,E$ | $E$ | $+r=(21,6,1,1)$ | 42 |
| $E\,R$ | $E$ | $+r=(21,6,1,1)$ | 44 |
| $E\,E$ | $E$ | $+e_0=(0,0,0,1)$ | 2 |

An eraser as operator meets the application cell, leaving one eraser at the result and sending one into the argument. It erases the argument tree and meets its own residuals on paired leaf wires. With $R$ as operator, its first wrapper application produces $(E\,P)\,Q$, which likewise yields $E$. These cases explain the two different step counts for identical net recycling. All four channels terminate with zero cyclic wires and zero cell-bearing vicious circles.

Start with $2R+E$. Choose $RR,\ RE,\ EE$, in that order. The populations are
$$
 2R+E \longrightarrow 3R+2E \longrightarrow 2R+2E \longrightarrow 2R+E.
$$
The bath increments sum to zero componentwise. For example **$(22,9,12,13)$** is a sufficient initial bath. The componentwise maximum debits observed from the start of each collision for one reproducible schedule are $(21,9,12,2)$, $(1,0,0,11)$, and $(1,0,0,1)$, respectively. The successive bath balances at collision boundaries are $(22,9,12,13)$, $(1,3,11,11)$, $(22,9,12,12)$, and the initial balance. The schedule numbers the operator and then the argument in principal-tree preorder, children 1 then 2, followed by the application cell. At each step it chooses the least pair of cell IDs in increasing lexicographic order within the eager refund class, or within the other class if no refund exists. Newly created cells get increasing IDs in old endpoint order, smaller old ID first, then auxiliary 1 before 2.

A looser reserve follows from the rule counts alone. For $RR$, even ignoring all interim refunds, the total debits are $(39,21,47,2)$. For $RE$ at most 27 eraser debits and one application debit suffice. For $EE$ one application and one eraser debit suffice. Thus $(39,21,47,29)$ covers the entire period irrespective of reduction tie-breaks. This also gives a way to verify finite repeatability without reproducing the smaller schedule.

**Minimality and persistence.** One species has just one ordered successful homocollision and hence one fixed product multiset under these rules and deterministic recursive cleavage. If that species has a positive net yield, there is no second successful channel with a negative yield to recycle its excess. Elastic aborts contribute zero. Thus two is the minimum **number of species** for positive amplification and separate catabolic recycling. The 29 and 1 are constructive cell counts. A lower bound of 29 on replicator size has not been established. This proves the existence of exactly periodic flux in a finite closed bath. Under unrestricted random pairing, an eraser can consume an essential operator. The all-eraser population cannot synthesize a first duplicator.

## 3. Typing the collision

A direct cut between selected conclusions and an application of one closed value to another have different interfaces. For a cut the equation is $S=T^\perp$. For application the operator must have type $A\multimap B$ and the argument must supply $A$. In a one-sided presentation the application context exposes the appropriate dual at each connection. In particular, two **single-conclusion closed proofs** of $S$ and $S^\perp$ cannot directly meet in consistent unit-free MELL. Their cut would prove the empty sequent. The same obstruction applies after any sound first-order instantiation. MC2 allows other conclusion sites. The following comparison for one-port packages uses the question's ordered application and tensor cleavage. [Fontana and Buss, §2.2, Figure 5, §2.3, equation 9, and Appendices B–C](https://pure.iiasa.ac.at/id/eprint/4999/7/WP-96-027.pdf)

| Discipline on prevalidated packages | Active closure under the stated interface | Cost to decide type compatibility of a chosen encounter |
|---|---|---|
| Untyped four-symbol net | Yes, with exactly the two species of §2. | No type test. Ordered `APP` admission checks one bath coordinate in $O(1)$. A local principal-pair dispatch is $O(1)$. |
| Monomorphic MELL, fixed finite root formulas | A closed vessel of consumed functions and arguments has strictly descending total interface size. Box copying inside a collision does not avoid this bound. | One root-tag test and one type-ID equality for application, or one comparison with a cached dual ID for cut, all $O(1)$. With raw trees the worst case is linear structural comparison. |
| Rank-1 schemes over ordinary MELL | Yes, with fresh instances per encounter and the ability to package a closed normal product at its general scheme. There is a typed witness below. | Finite first-order unifiability of both instantiated interfaces, including the occurs check. Worst case $\Theta(n)$ time with a linear unification algorithm on shared graphs and $O(n)$ workspace. |
| Elementary or light affine/linear proof nets | Monomorphic interfaces obey the same descent. Intact stratified boxes also obstruct repeated *surface* application as detailed below. Opening products afresh at the flask boundary changes this answer. | Prevalidated ground decorated interfaces admit the same constant-time ID test. External rank-1 schemes over fixed modal constructors admit the same first-order bound. Inferring boxes, levels or quantifiers from raw nets is a separate problem. |

Here $n$ is the combined reachable size of the two scheme bodies, measured in nodes plus edges. Variables of distinct molecules must be freshened apart, including two instances of one species. Repeated occurrences in one scheme retain their sharing. Represent duality by polarity or interned dual nodes, including paired positive/negative occurrences of a variable. One can give each variable and constructor its dual mate, propagate identifications to both mates, and reject a class identified with its dual as well as constructor clashes and occurs cycles. This is ordinary finite syntactic duality; no associativity, commutativity, logical equivalence or higher-order unification is implicit. Processing mate nodes or paired identifications only incurs a constant factor with bounded arity and shared graph closures. A union–find implementation can instead give a near-linear $O(n\alpha(n))$ bound. An expanded substitution or fully printed instance can be exponentially larger. Neither whole-program Damas–Milner inference nor proof search occurs in this cost. Cached pairs of immutable schemes can of course amortize repeated tests. [Paterson and Wegman, *Linear unification*](https://doi.org/10.1016/0022-0000(78)90043-0) · [de Champeaux, graph representation and implementation correction](https://doi.org/10.1016/0022-0000(86)90003-6)

**Monomorphic obstruction.** Count every connective and atom occurrence in the finite root formula of each molecule. A collision replaces $A\multimap B,A$ by $B$. Its decrease before cleavage is $1+2|A|$ for $|A\multimap B|=1+|A|+|B|$. Each tensor cleavage decreases the sum by one more. Even if identical subformulas share memory, this is a well-founded mathematical measure on the unfolded formulas. One cannot indefinitely regenerate every consumed fixed-type species. This proof uses the one-port protocol and excludes retyping products, replenishing whole proofs, retaining both reagents, and silently treating a boxed function as an inexhaustible reagent.

**A typed witness without recursive types.** Ordinary MELL can copy a *closed box*, including contraction links inside its payload, and can derelict a copy. These operations give a direct example under external rank-1 schemes. Right-associate tensors in the following types.

$$
\begin{aligned}
H &:\ \forall a.\ {!a}\multimap
       \bigl(a\otimes a\otimes {!a}\otimes {!a}\bigr),\\
K &:\ \forall a b.\ {!a}\multimap(b\multimap b),\\
I &:\ \forall b.\ b\multimap b .
\end{aligned}
$$

Build $H$ by contracting its $!a$ input to four uses, derelicting the first two, and tensoring the four leaves. Build $K$ by weakening its $!a$ input and returning the closed identity. $I$ is the linear identity. Include the two closed promotions $B_H={!H}$ and $B_K={!K}$ as distinct species. The notation means promotion of a closed monotype instance with its type variables generalized **outside** the box's type scheme. It requires no quantifier in argument position. The five species are $H,K,I,B_H,B_K$.

For $X=H,K$, the only channels besides identity applications are $H\,B_X\to 2X+2B_X$ and $K\,B_X\to I$. The operator $I$ consumes itself and returns its argument. A promoted function in operator position has no exposed arrow under this protocol. These observations cover all ordered pairs and close the species set. For $H\,B_H$, take the outer $a$ to be a *fresh monotype instance* of the arrow type of $H$. The inner type variable is independent of the outer $a$. The two derelicted copies expose operational $H$'s again, and the other two have the original promotion. The occurs check succeeds. Typing a monomorphic bound variable applied to itself would instead require a cyclic equation.

One balanced sequence, in order, is
$$
 H\,B_H,\qquad H\,B_K,\qquad K\,B_H,\qquad K\,B_K,\qquad I\,I,\qquad I\,I .
$$
For example, start with one of each of the five species. The first collision adds a net $H+B_H$. The second consumes an $H$ and adds $2K+B_K$ net. The next two remove $2K+B_H+B_K$ and produce $2I$. The final two remove those extra identities. All five populations return exactly. Every step is a finite proof reduction. A faithful resource-charged implementation would have a finite reserve for this finite period. Its precise four-cell mass and reserve depend on how promotions and box doors are compiled. Labeling a bare fan “contraction” supplies no such lowering. In particular $H\,B_H$ uses genuine copying of a boxed duplicator; the bare three-cell $\Delta$ in the note does not have this behavior.

**What stratification changes.** For an intact elementary/light multiplicative–exponential net, fix depth zero at the actual package surface across collisions. Use ordinary surface arrow application, preserve the boxes on products, and cleave only an exposed tensor. Count surface arrow introductions across the whole flask. A successful application of a closed cut-free function consumes one. Multiplicative rewrites cannot manufacture more introductions. A box copy duplicates its *contents* at positive depth, and the stratified exponential rules preserve the depth of surviving logical links. Weakening can only discard them. The application device supplies an elimination, and cleavage removes a tensor. Thus the count strictly decreases even if scheme variables are renamed on every collision, provided re-instantiation changes only annotations. This argument is for the pure arrow/tensor/stratified-exponential interface, with no new abstraction created by re-elaboration. In particular ordinary MELL's arbitrary $!a\multimap a$ dereliction used for the first two leaves of $H$ is unavailable here. [Baillot and Mazza, §1.3, depth stratification and round-by-round elimination](https://arxiv.org/pdf/0801.1253) · [EAL rules for promotion and contraction, Figure 1](https://www.kurims.kyoto-u.ac.jp/~terui/inferEALfinal.pdf)

A different flask can deliberately take closed programs out of their transport boxes between collisions. For example, a contraction-only diagonal has type $!a\multimap(!a\otimes(!a\otimes !a))$, a derivation valid with the elementary/light contraction on exponential assumptions. If the boundary promotes each closed argument freshly, strips the three returned closed boxes, and reinstantiates each closed program, this diagonal applied to itself yields three callable diagonals. With linear identity $I$, the channels are $D\,X\to3X$ and $I\,X\to X$ for $X=D,I$, using the promotion adaptor only for $D$. One each of $D\,D,D\,I$ and two $I\,I$ balance. Here the repeated *boundary opening* restores surface arrows. A bound on normalizing one stratified proof cannot decide survival in a reactor that changes its boundary this way. EAL's elementary bounds and light logic's polynomial bounds at fixed depth describe normalization under their respective hypotheses. A collision-time inference algorithm and a boundary policy must be specified separately. [Girard, *Light Linear Logic*, Theorem 3](https://girard.perso.math.cnrs.fr/LLL.pdf)

Finally, “reactive” can also mean **will commit with this bath**. No entry in the compatibility column decides that question. Under the note's bounded deterministic evaluator it requires, in the worst case, running the scheduled interaction steps up to the cap, checking bath guards and testing the result for circles and cleavage. Existential scheduling is another decision problem. For unlimited fuel the untyped rewrite dynamics need not normalize. Fontana and Buss report implementations of MC0 and Damas–Milner MC1 and explicitly leave MC2 unimplemented. Their Appendix B's let-based collision and observed MC1 organizations are historical evidence for MC1. The typed and untyped closures constructed here use the consumptive reactor and explicit product conventions stated above. [Fontana and Buss, §§2.2.4–2.3 and Appendix B.3](https://pure.iiasa.ac.at/id/eprint/4999/7/WP-96-027.pdf)
