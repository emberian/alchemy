> **Provenance:** Blind Wave 2 architectural critique and closed-box rank-1 `MELL` specification by **Kimi** (`kimi-code`).
> **Supervisor note:** Verified against `START.md` and `reviews/01`. Note one correction to §8 item 6 (line 552): deleting *all* copies of `H` cannot regenerate `H` from `B_H` alone because only `H` carries dereliction (`B_H` has root `!T_H`, not an arrow); rather, `H` recovers from 1 surviving copy (`H + B_H -> 2 H + 2 B_H`), while *total* deletion of `K` recovers endogenously via `H + B_K -> 2 K + 2 B_K`.

# Blind critique: the chemistry is not yet the proof-net chemistry

## Scope and verdict

I read `START.md`, `TERMINAL.md`, `README.md`, `HORSESHIT.md`, `sources/42-claude-proofs-that-run.md`, and `sources/11-astra-ltu.md` in full. To check the central claims rather than only their summaries, I also read `notes/01`, `notes/02`, `reviews/01`, `reviews/03`, and the reactor/proof-net implementations in `src/inet.rs`, `src/mll.rs`, and `src/flask.rs`. I inspected the relevant stellar-resolution and MLL/MLL2I material in ``emberian/stella``. I did not modify `alchemy` or run its test suite; the proposed cycle below is a mental/net-level audit, not an executed result.

The shortest verdict is:

1. **The repository has implemented an interesting conserved combinator dynamics, but not yet Fontana's typed proof-net reactor.** The two existing implementations do not share a semantics. A root type guard would not repair this: the internal annihilation/commutation rules themselves have to be the image of typed cut-elimination.
2. **“Formulas are conserved quantities” is the wrong invariant for the desired system.** Cut consumes formulas; contraction duplicates them; rank-1 instantiation changes their ground instances. The clean statement is: *typed interfaces are preserved, while structural mass is conserved by exchange with a bath.* Those are separate constraints.
3. **The smallest calculus that runs the proposed `{H,K,I,!H,!K}` cycle without box-door machinery is not full MELL. It is unit-free, one-sided MELL with closed promotion only, generalised axioms, and rank-1 schemes confined to the flask boundary.** Closed boxes have no auxiliary `?`-doors. That removes the actual source of the door spaghetti.
4. **The cycle does work on that fragment, with no pointer-sharing cheat at box boundaries.** Application is a genuine multiplicative cut against a typed application context. Each `H !X` uses a three-node binary contraction tree, hence three physical box duplications, followed by two derelictions. A full period consumes six fuel tokens if duplication is driven.
5. **This fragment is deliberately not full MELL.** It cannot box a proof with free exponential context. If full contextual promotion is a requirement, the door problem returns and one should use a standard local sharing/lowering calculus rather than pretend the closed-box rules cover it.
6. **A finite bath destroys the unrestricted strong-confluence intuition.** Two redexes can compete for the last monomer. Typing does not solve that. The implementation must either specify a deterministic transactional chemistry or represent resource tokens as explicit local participants.
7. **The current closed, irreversible turnover is a carrying-capacity result, not non-equilibrium self-maintenance.** A driven version must consume a fuel and produce a waste. The candidate period below has net reaction `6 F -> 6 W`, not zero free-energy cost.

The most important next experiment is therefore not another larger untyped replicator. It is a small typed arena that executes this exact cycle, emits every box-copy/erasure trace, and proves type and ledger preservation over that arena.

---

## 1. The framing gap

### 1.1 What Find 1 asks for

Find 1 in `sources/42` asks for well-typed MELL proof nets in which collision is cut and formulas are conserved quantities. The chemically important properties are not merely “graphs” and “finite memory”:

- a logical notion of valid molecule;
- reaction by a dual typed interface;
- subject reduction under cut-elimination;
- non-linearity located specifically in the exponential rules;
- an exact account of what is consumed, copied, erased, and returned.

The project instead has:

- `src/mll.rs`: unit-free multiplicative nets, with formula trees and an atomic matching, and whole-cut path composition;
- `src/inet.rs`: untyped one-root interaction-combinator packages, ordered `APP`, four cell kinds, and a four-component bath;
- `src/flask.rs`: two different population reactors over those unrelated representations.

`HORSESHIT.md` accurately acknowledges the missing MELL bridge. The deeper issue is that the missing bridge is not just a checker or compiler pass. **The successful untyped replicators are not evidence that the same organisations are typable or survive under MELL cut-elimination.** Their load-bearing rules include choices that are not MELL rules.

### 1.2 The combinator labels are not proof-net types

Calling `CON_0` a lambda/par receptor, `CON_1` a tensor, `DUP` a contraction, and `ERA` a weakening does not make the four-symbol system a polarized MELL implementation.

In MLL, the principal multiplicative cut is between **dual** links, `⊗` against `⅋`. The combinator reactor instead annihilates equal labels and commutes distinct binary labels. Its optional `CON_0/CON_1` mismatch is a useful substrate restriction, but it is not the MLL correctness criterion. Likewise:

- Lafont's genetic code `!π` is an encoding construction, not thereby a MELL promotion box;
- a bare `DUP` fan is not thereby a correctly contextualised contraction;
- a free one-cell eraser is not thereby a well-typed weakening of a particular formula;
- full `CON_0/CON_1` commutation is especially difficult to reconcile with the claim that the former is abstraction and the latter is tensor pairing.

A sound typed system can reuse the packed port arena. It cannot reuse the informal logical meanings without a translation and a simulation theorem.

### 1.3 Formula conservation is not the desired conservation law

For fixed ground MLL interfaces, ordinary cut preserves a **net boundary charge**: it removes one `A` and one `A⊥`. It does not conserve the multiset or total size of formulas. The proposed rank-1 reactor goes further:

- application consumes an arrow interface and leaves its result;
- box contraction duplicates every formula annotation in a payload;
- weakening discards them;
- fresh instantiation replaces a variable by a potentially large formula;
- re-generalisation of a closed product is a boundary operation, not MELL cut-elimination.

Thus “mass and types constrain reactions” is coherent; “formulas are conserved quantities” is not, unless “conserved” is weakened to a carefully defined charge on fixed ground boundaries. The project should stop using the latter slogan as if it supplied the mass invariant.

---

## 2. Recommended calculus: closed-box rank-1 MELL

### 2.1 Formulas and interfaces

Use one-sided, unit-free formulas

```text
A,B ::= α | α⊥ | A ⊗ B | A ⅋ B | !A | ?A
```

with the usual involutive duality. Function types are notation:

```text
A ⊸ B  :=  A⊥ ⅋ B
(!A)⊥  =  ?A⊥
(A ⊗ B)⊥ = A⊥ ⅋ B⊥
(A ⅋ B)⊥ = A⊥ ⊗ B⊥
```

A molecule is a prevalidated, cut-free proof net in the following fragment:

- `⊗`, `⅋`, axiom, and cut links are standard;
- `?A` has dereliction `d_A : A -> ?A`, binary contraction `c_A : ?A,?A -> ?A`, and weakening `w_A : -> ?A`;
- a promotion `!A` is a **closed box**: its payload is a closed proof of `A`, with no other external conclusions and therefore no auxiliary context doors;
- axioms may be used at an arbitrary formula, not only at atoms. This avoids unnecessary η-expansion of identities at `!A`.

The last two conditions are the crucial design choice. Closed promotion is enough for `!H` and `!K`. Generalised axioms let the retained `!a` branches of `H` be identity wires. If those branches were η-expanded into atomic axioms, they would introduce exactly the open contextual boxes that this fragment is intended to avoid.

Rank-1 quantification is external to the proof nets. A species may carry a scheme such as `∀a. F(a)`. On each encounter, both schemes are freshly instantiated; first-order unification with an occurs check decides whether the proposed cut is type-correct. Closed products may be re-generalised at the flask boundary. There is no quantifier node inside a box and no polymorphic self-application equation.

This is a small reactor-specific fragment of MELL, not a new universal logic.

### 2.2 Collision is cut, not `APP`

Suppose the operator proves

```text
O : A⊥ ⅋ B
```

and the argument proves `X : A`. Construct the ordinary dual application context

```text
@A,B = ⊗(X:A, id_B:B⊥) : A ⊗ B⊥
```

where `id_B` is a generalised identity wire from `B⊥` to the free result port `B`. Then introduce the genuine cut

```text
Cut_{A⊥ ⅋ B}(O, @A,B).
```

The multiplicative rule below creates one cut on `A/A⊥` and one on `B/B⊥`. The latter meets `id_B` and is spliced away, leaving the operator's `B` output at the flask result boundary. The remaining domain cut is the actual operator/argument reaction.

After this derived `CALL` sequence, the outer `⅋` and application `⊗` are gone and one domain cut remains. Its net live-cell change is

```text
CALL:  -1 ⅋ +1 Cut
```

with all types determined by the collision unifier. A boxed value has no exposed arrow and is inert as an operator. This preserves the ordered function-call protocol of the candidate cycle while replacing the untyped `APP` cell by ordinary proof-net cut-elimination.

This protocol matters. If **every** dual boundary port of every molecule is allowed to collide, the five-species closure proof in `reviews/01` no longer applies. That proof is for directed function application, not arbitrary multi-conclusion cut.

### 2.3 Nodes used during reduction

In addition to logical links, use two transient typed processes:

- `δ_A`: a copier with one principal input and two copy branches;
- `ε_A`: an eraser with one principal port.

They are not free-standing molecules and never appear in a canonical cut-free product. A box body presented to a copier or eraser is cut-free. This is automatic for the normal-form-package reactor and avoids needing a rule that asynchronously duplicates an already-active cut inside a box.

Write `g` for a rooted node with `k` premises and one principal conclusion. Here `k=2` for `⊗`, `⅋`, and contraction; `k=1` for a closed box and dereliction; `k=0` for weakening. All rules below are constant-size graph productions. Copying or erasing a large box is a sequence of such steps, never a single “clone this subgraph” operation.

### 2.4 Exact local rules

**Axiom cut (`AX`).** If a cut at `A` meets one end of an identity wire `A -- A⊥`, delete the cut and wire and splice the two remaining neighbours. A closed zero-cell wire may be quotiented away.

```text
Cut(A, Ax(A,A⊥), y)  ->  splice(the other axiom end, y)
Δlive:  -Cut
```

**Multiplicative cut (`MP`).**

```text
Cut(⊗(a:A,b:B), ⅋(a':A⊥,b':B⊥))
    -> Cut_A(a,a') + Cut_B(b,b')
Δlive:  +Cut -⊗ -⅋
```

**Promotion/dereliction (`B/d`).** Let `b` be a closed box with payload root `x:A`, cut against dereliction `d` whose premise is `y:A⊥`. Remove the border and dereliction and move the existing cut to the payload:

```text
Cut(!A box[x:A], d_{A⊥}[y:A⊥])  ->  Cut_A(x,y)
Δlive:  -Box -d
```

There are no auxiliary doors to redirect.

**Promotion/weakening (`B/w`).** Start a local erasure of the closed payload:

```text
Cut(!A box[x:A], w_{A⊥})  ->  ε_A(x)
Δlive:  -Cut -Box -w +ε
```

The payload is recycled by `E/g` and `E/ax` below; it does not disappear by pointer deletion.

**Promotion/contraction (`B/c`).** Let the contraction premises be `y1,y2 : ?A⊥`. Remove the old border and contraction. Put a copier on the payload root, put each of its two branches inside a fresh closed-box shell, and cut each shell against the corresponding contraction premise:

```text
Cut(!A box[x:A], c_{A⊥}(y1,y2))
    -> δ_A(x) with branches z1,z2
       + Cut(!A box[z1], y1)
       + Cut(!A box[z2], y2)
Δlive:  +Cut +Box -c +δ
```

The old box and cut can be reused as one of each pair. This is a constant-size shell rewrite. The actual payload duplication is performed by `C/g` and `C/ax`.

**Local copying through a node (`C/g`).** For `g` of arity `k`, with old premises `x_i` and old copier branches `y_j`, `j=1,2`:

```text
δ_G ⋈ g(x1,...,xk)
    -> g_1 connected to y_1, g_2 connected to y_2
       + for each i, δ_{A_i}(x_i)
       + internal wire δ_i.branch_j -- g_j.premise_i
Δlive:  +g +(k-1)δ
```

For a unary closed box this creates two box shells and moves one copier into the payload. For a nullary weakening it creates two weakenings and refunds the copier. For binary nodes it is the usual local commutation square, now with typed ports and a justified MELL origin.

**Copier completion on an identity wire (`C/ax`).** Two matching copiers arriving from opposite ends of an axiom annihilate and splice copy 1 to copy 1 and copy 2 to copy 2:

```text
δ_A ⋈ δ_{A⊥}  ->  two straight splices
Δlive:  -2δ
```

The polarity/duality check prevents accidental annihilation of unrelated typed copy processes.

**Local erasure through a node (`E/g`).**

```text
ε_G ⋈ g(x1,...,xk)  ->  ε_{A_1}(x1) + ... + ε_{A_k}(xk)
Δlive:  -g +(k-1)ε
```

At `k=0`, both nodes vanish. At `k=1`, the eraser proceeds through the border or link. At `k=2`, one additional eraser is required.

**Eraser completion on an identity wire (`E/ax`).**

```text
ε_A ⋈ ε_{A⊥}  ->  nothing
Δlive:  -2ε
```

**Product cleavage (`CLEAVE`).** If a result root is `A ⊗ B` and its two premise regions have no cross-links, remove the root tensor and return the two independent molecules:

```text
root-⊗(P,Q)  ->  P + Q
Δlive:  -⊗
```

Cleavage is packaging, not cut-elimination, and must remain explicit in the stoichiometry.

For a valid molecule, these are the standard MELL exponential reductions with copying and erasure expanded into local processes. Type preservation follows from the corresponding MELL subject reduction plus a direct read-back theorem for `δ` and `ε`; it should not be inferred merely from the port types remaining locally consistent.

---

## 3. Exact bath and free-energy accounting

### 3.1 Structural bath

Use nine structural inventories:

```text
X = Cut, T = ⊗, P = ⅋, B = closed Box,
D = dereliction, C = contraction, W = weakening,
δ = transient copier, ε = transient eraser.
```

Axiom wires and packaging boundaries carry zero structural mass. Every rule has

```text
Δbath_k = -Δlive_k
```

for every `k`. Therefore `bath_k + live_k` is exactly invariant. The debits and credits follow directly from the rules:

| Rule | Net live change | Required bath debit / credit |
|---|---|---|
| derived `CALL` | `+X-P` | debit `X`, credit `P` |
| `AX` | `-X` | credit `X` |
| `MP` | `+X-T-P` | debit `X`, credit `T,P` |
| `B/d` | `-B-D` | credit `B,D` |
| `B/w` | `-X-B-W+ε` | debit `ε`, credit `X,B,W` |
| `B/c` shell | `+X+B-C+δ` | debit `X,B,δ`, credit `C` |
| `C/g`, arity `k` | `+g+(k-1)δ` | debit `g` and, if `k=2`, one `δ`; if `k=0`, credit one `δ` |
| `C/ax` | `-2δ` | credit two `δ` |
| `E/g`, arity `k` | `-g+(k-1)ε` | credit `g`; if `k=2`, debit one `ε`; if `k=0`, credit one `ε` |
| `E/ax` | `-2ε` | credit two `ε` |
| `CLEAVE` | `-T` | credit `T` |

For a closed body `N`, a complete copy creates exactly one additional copy of every node in `N`; all copier tokens cancel by the end. A complete erasure returns every node in `N`; all eraser tokens cancel. If `n_2(N)` is the number of binary nodes, `1+n_2(N)` is a simple conservative reserve bound for live copier or eraser working capital. A lower peak is schedule-dependent, exactly as the current repository's refund-first example demonstrates.

Each microstep is `O(1)`. Copying or erasing `N` is `O(|N|)` total local work. A finite bath bounds live cells but does not make competing debits confluent.

### 3.2 Free energy and fuel

Let `γ_k` be the formation free energy of a live cell of kind `k` relative to its bath monomer. For rule `r`, define

```text
ΔG_r = Σ_k γ_k Δlive_k(r)       (non-copying rules)
ΔG_B/c = Σ_k γ_k Δlive_k(B/c) - Δμ,
Δμ = μ_F - μ_W > 0.
```

Every `B/c` event additionally performs `F -> W`: it consumes one finite-bath fuel token and produces one waste token. In an ideal chemostat, local forward/reverse rates must satisfy

```text
k_r / k_-r = exp(-β ΔG_r).
```

The simplest energy model sets all structural `γ_k=0`; then box duplication has `ΔG=-Δμ`, every other rule is thermoneutral, and only `B/c` is forward-biased. More realistic node energies can be inserted without changing the ledger.

For a physical rather than merely computational interpretation, every production needs its inverse production with the inverse bath update. Reverse reduction is nondeterministic and can have many predecessors; that is acceptable chemistry, but it is not a normalisation algorithm. If the implementation keeps only forward rules, it must describe itself as a driven coarse-grained reactor, not as microscopically reversible physics.

A closed vessel has finite `F` and stops when it is exhausted. A maintained nonequilibrium flask needs a chemostat that resets `W` to `F`, supplying `Δμ` per reset. This directly repairs the perpetual-motion blind spot in the current closed turnover experiments.

---

## 4. Mental execution of `{H,K,I,!H,!K}`

### 4.1 The species

Use right-associated tensors and define

```text
H : ∀a. !a ⊸ (a ⊗ a ⊗ !a ⊗ !a)
K : ∀a b. !a ⊸ (b ⊸ b)
I : ∀b. b ⊸ b.
```

`H` contracts its `!a` input four ways through **three binary contraction nodes**, derelicts two branches, and uses generalised identity wires on all four output branches. The two non-derelicted branches are identities at type `!a`, not hidden open promotions.

`K` weakens its `!a` input and returns the closed identity on `b`. `I` is the usual identity. `B_H=!H` and `B_K=!K` are closed promotions of fresh monotype instances of the corresponding closed function proofs.

All three function species are valid in this fragment. No quantifier appears in a net, no recursive type is needed, and no box has a free exponential context.

### 4.2 `H B_X` at the net level

Let `X` be either `H` or `K`, and let `T_X` be its fresh monotype function type.

1. `CALL` unifies the argument type with `!T_X`, removes the outer application `⅋/⊗` pair, splices the result identity, and leaves a cut between the input contraction tree and `B_X`.
2. The outer contraction fires `B/c`. The closed box is duplicated locally, payload included. Each copy meets a second-level contraction, so two more `B/c` events fire. The result is four independent physical copies of `B_X` attached to the four input branches.
   - No auxiliary doors are crossed: every payload is closed.
   - If `X=H`, nested contractions and any nested closed boxes are copied by the same typed `C/g` rules.
   - The body is not merely hash-consed or referenced twice. Each copy's nodes are paid for from the bath.
3. On the two dereliction branches, `B/d` removes the box border and dereliction. The resulting cut meets the generalised identity leading to the corresponding `a=T_X` output leaf, so `AX` splices the payload proof directly to that leaf. These become two bare `X` products.
4. On the two retained branches, the copied box meets a generalised identity at `!T_X`; `AX` connects each box directly to an output leaf. These remain two genuine `B_X` products.
5. The three output tensor roots have independent premise regions and are removed by `CLEAVE`.

The result is exactly

```text
H B_X  ->  X + X + B_X + B_X.
```

The box count provides a useful audit: three `B/c` events add three shells and two `B/d` events remove two, so the one input box becomes the two output boxes. Three additional payload bodies are constructed, giving four bodies total: two opened and two still boxed. Nothing is left behind a box border and no global “copy box” operation is hidden in a rule.

Each such reaction consumes **three fuel tokens** and produces three waste tokens.

### 4.3 `K B_X` and `I X`

For `K B_X`, `CALL` leaves the box cut against weakening. `B/w` starts an eraser into the closed payload; `E/g` and `E/ax` recycle every payload node. The already-present inner identity in `K` becomes the result:

```text
K B_X  ->  I.
```

No free erasure occurs and no copying fuel is consumed.

For `I X`, the two cuts generated by application collapse through the identity axiom. The result is `X`; in particular `I I -> I`.

A boxed species cannot be an operator because its root is not an arrow. `H` and `K` accept only arguments whose root instantiates to `!a`; the unboxed `H,K,I` roots are arrows and do not. `I` accepts every species and returns it. These are all the directed channels, so the set is algebraically closed under the stated protocol.

### 4.4 A balanced driven period

Starting with one of each species, use the six collisions already proposed in the repository:

```text
1. H B_H  -> 2H + 2B_H
2. H B_K  -> 2K + 2B_K
3. K B_H  -> I
4. K B_K  -> I
5. I I    -> I
6. I I    -> I
```

The five populations and all nine structural bath inventories return exactly to their initial values. The only net bath change is

```text
6 F  ->  6 W.
```

Hence the period's free-energy change is exactly `-6Δμ`, independent of the structural `γ_k`, because every structural inventory is restored. With no fuel this is not a repeatable driven cycle. With finite fuel it runs only while fuel remains. With a `W -> F` chemostat it is a legitimate driven turnover rather than a closed-box perpetual-motion claim.

---

## 5. Attempts to break the proposal

### 5.1 Open boxes break the shell rule immediately

If a box proves `!A` in context `?Γ`, contraction must duplicate or otherwise share every `?Γ` door as well as the main `!A` conclusion. The closed-box `B/c` rule has nowhere to put those wires. Applying it to an open box would drop or capture context.

This is a real boundary of the result, not an implementation detail. The proposal is closed-box MELL. Full MELL requires auxiliary-door rules, a sharing-graph discipline, or an equivalent local lowering.

### 5.2 Atomic-only axioms can reintroduce the open boxes

The retained `!a` outputs of `H` look innocent in term notation. If identities must be η-expanded to atomic axioms, the identity at `!a` exposes a promotion with context. That would invalidate the claim that the cycle needs only closed boxes.

The proposal avoids this by allowing generalised axioms at arbitrary formulas, which are standard proof-net identities. An implementation that insists on atomic-only axioms must either handle the resulting open boxes or demonstrate an equivalent closed-box normal form before the collision.

### 5.3 Sharing a payload instead of copying it changes the chemistry

An immutable DAG can make two box handles share one payload. That may be an excellent implementation optimisation, but then the reaction has not duplicated structural mass. Charging for imaginary copies while physically sharing them makes the bath a fee schedule, not a mass invariant.

There are only two honest choices:

- physically expand the two payloads through local copying and charge every created node; or
- define a shared-box calculus whose mass is based on handles, references, and payload ownership, with explicit reference-count and garbage-collection reactions.

The first is smaller and is what the trace above uses.

### 5.4 Root type-checking alone is insufficient

Even if every collision unifies correctly, an untyped internal `COMM` can duplicate or rearrange a net in a way that has no MELL derivation. Conversely, rejecting every constructor clash can abort valid reductions if the compiler introduced an encoding clash rather than a logical mismatch.

The required theorem is whole-net simulation: every arena step corresponds to an allowed MELL reduction or to part of the local copy/erasure expansion, and read-back produces a valid net. A root guard is only the admission condition.

### 5.5 Rank-1 generalisation is an extra boundary rule

The cycle relies on freshening, instantiation, and re-generalising closed products. Those operations are not performed by MELL cut links. They must be explicit in the reactor semantics. In particular, `B_H` contains a monotype instance of `H`, while the species `B_H` has its scheme generalised outside the box. Confusing those levels would either reject the self-copy or smuggle in polymorphic `!`/recursive types.

The occurs check succeeds because the outer `a` is instantiated with a fresh monotype instance of `H`; the variables inside that instance are independent of the outer scheme variable. This should be tested with two instances of the same species, not just distinct type names.

### 5.6 The closure depends on directed application

The “only reactive channels” argument is false if arbitrary dual conclusions may react. It is valid for the distinguished operator-root/argument-root protocol defined above. A more Fontana-like reactor allowing arbitrary conclusion-site cuts needs a new closure analysis and may synthesise products outside the five-species set.

### 5.7 Finite resources destroy schedule independence

Lafont's strong confluence assumes that the right-hand side of a rule is available. A shared finite bath adds a global precondition. One redex can consume the last copier or cell needed by another, and refund-first scheduling does not remove all such choices.

A transaction with rollback defines one deterministic chemistry but makes an otherwise possible reaction look elastic under an unlucky schedule. A whole-soup arena with persistent blocked redexes defines another. Neither may claim the unlimited-bath confluence theorem without qualification. For the first typed prototype, conservative reservation plus a fixed schedule is the clearest choice; for a physical reactor, resource tokens should be explicit participants adjacent to the redex.

### 5.8 Normalisation does not imply de novo organisational synthesis

Cut-elimination computes normal forms of already valid proofs. Closed-box copying duplicates existing payloads. Cleavage partitions existing results. None of these is arbitrary proof search or spontaneous construction of a new promotion from monomers.

Consequently, the five-species construction demonstrates typed self-maintenance, not de novo emergence. An unseeded typed soup needs a grammar for generating valid proof nets and a declared set of constructive assembly reactions. Enumerating arbitrary port matchings is not a substitute: most matchings are not correct proof nets, and reverse graph productions define a very different chemistry from forward normalisation.

### 5.9 The driven cycle is not yet evidence of biological organisation

The five-species cycle is a useful witness, but `I` reacting with everything and `H` accepting every closed box are extremely broad specificities. Types here constrain shape, not semantic function. A chemically interesting type system may need atomic resource markers, refinements, or capabilities in addition to rank-1 MELL. Otherwise the first typed flask may be dominated by generic identities and copying just as the untyped one is dominated by erasers.

---

## 6. Why this fragment rather than the named alternatives

### Girard's full MELL boxes

Full MELL is the semantic baseline and supplies exactly the needed dereliction, contraction, and weakening. Its promotion rule also permits non-empty `?` contexts. Those auxiliary doors are the source of the global copying and commutative-cut complexity. Full boxes are necessary for a general implementation, but unnecessarily large for sealed molecules and the proposed cycle.

The closed-box restriction is therefore a semantic simplification, not an optimisation trick. It should be named as such in the project claims.

### Lafont's polarized/combinator lowering

Lafont supplies the right implementation idea: replace global box operations by local agents and interactions. The `C/g` and `E/g` rules above deliberately borrow that approach. But a universal combinator system can erase its logical provenance. Once every constructor commutes with every fan and type labels are absent, logical cut has been replaced by general graph computation.

The recommended route is to use Lafont locally **below a typed MELL read-back**, not to identify arbitrary interaction-combinator reduction with MELL. [Lafont, *Interaction Combinators*](https://doi.org/10.1006/inco.1997.2643) and *From Proof-Nets to Interaction Nets* are the relevant distinction.

### Guerrini/Asperti sharing graphs

Sharing graphs solve a harder problem: local, optimal or controlled sharing for general higher-order computation. Their fans, brackets/croissants, levels, and context semantics manage which duplications may interact. That machinery is appropriate if the goal is Lévy-optimal reduction or full open-context boxes. It is not minimal for closed-box chemistry.

Find 3's optimal-reduction oracle is therefore not a prerequisite for Find 1. Optimality and chemical conservation are different requirements. The [Asperti/Guerrini mini-course](https://www.cs.au.dk/~gerth/MC/99/GraphReduction/index.html) also makes clear why global reductions and context preservation are subtle; importing that complexity before running the closed-box cycle would be a framing error.

### Mazza's symmetric interaction combinators and Find 65

Symmetric interaction combinators are a deterministic, expressive graph-rewriting model; symmetry and confluence do not supply MELL typing or resource conservation. Mazza's own work treats them as a model of deterministic computation, not as a finite-bath proof chemistry. See the [observational-equivalence/full-abstraction account](https://arxiv.org/abs/0906.0380).

Also, Find 65 itself links **Andris Birkmanis's _Non-Deterministic Interaction Nets_**, not a paper by Mazza. The two should not be conflated. Birkmanis's competing rules and multiple principal ports are relevant to stochastic/reversible chemistry and observation traces, but nondeterminism should be introduced at the reactor level deliberately. It should not undermine the deterministic subject-reduction oracle used to validate logical collisions.

### Girard's stellar resolution and `stella`

Stellar resolution is attractive for the collision interface: polarised rays already interact by first-order unification, and types can be treated behaviourally through tests. It may eventually replace the hard-coded rank-1 scheme language.

It does not yet solve the reactor's resource semantics:

- actualisation solves a whole diagram's unification problem, which is not the same as a constant-size local MELL copy rule;
- execution can duplicate stars/rays and discard unused ones as primitive substrate operations;
- passing behavioural tests does not by itself conserve structural mass;
- `stella`'s MLL2I exponential encoding is not a ready-made finite-bath MELL box reducer. Its own documentation records bounded-engine divergences around weakening/black-hole behaviour.

The clean near-term use of `stella` is therefore as a unification and typing experiment, with every duplication/erasure explicitly metered. It is not a shortcut around typed read-back and bath accounting. Find 8's “no semantics underneath” is a research direction, not evidence that the current untyped arena already has the desired types.

---

## 7. Repository-level blind spots

### 7.1 The two headline halves are narratively, not mathematically, integrated

The proof-net reactor, optimal evaluator, cubical normaliser, and silicon fabric all involve graphs, but their hard invariants differ:

- MELL chemistry needs subject reduction, exponential ownership, and resource accounting;
- optimal reduction needs Lévy-family preservation and read-back;
- cubical evaluation needs dimension substitution, cofibrations, `Glue`, and Kan composition;
- hardware needs placement, routing, migration, and energy measurements.

A fast untyped arena does not bridge those invariants. In particular, Find 3/9/25 are not evidence that the chemistry works, and Find 21's constant-size strong-confluence story does not survive the addition of a shared finite bath without qualification. The cubical work can proceed independently, but it should not lend credibility to the untyped flask's logical claims.

### 7.2 The implementation reduces whole structures where the prose says local chemistry

`src/mll.rs` implements MLL cut elimination by following alternating paths over the entire cut formula and rebuilding the surviving matching. That is a valid compact normal-form computation, but it is not an operational model of asynchronous local reactions. `src/inet.rs` is local, but untyped and transactional. Neither demonstrates **local typed MELL** reduction.

This distinction matters precisely at exponentials. A future `clone_box` or `erase_box` method would reproduce the same gap at a larger scale unless copy and erase are observable local processes in the semantics and ledger.

### 7.3 Organisation analysis is weaker than the phrase “self-maintaining” suggests

`CombinatorFlask::analyze_organisation` checks ordered pairs with one supplied probe bath. An abort contributes no products. Thus its closure report is conditional on that bath and schedule, not a theorem over all reachable bath states. “Produced at least once” also ignores rates and the fact that an essential catalyst may be consumed faster than it is regenerated.

The deletion-repair experiment is stronger and genuinely useful, but it is a specific perturbation, not a general resilience theorem. A typed organisation report should quantify over feasible bath states or explicitly include the bath in the species-transition relation.

### 7.4 Root tensor cleavage and normal-form packaging are chemical choices

`CLEAVE`, connected-component extraction, one-root packaging, and rollback determine molecular identity and stoichiometry. They are not forced by cut-elimination. Different choices change molecule counts, reactive sites, and the observed organisations.

The candidate cycle uses recursive tensor cleavage essentially. The typed report must therefore prove closure under **reduction plus this exact packaging policy**, not just under logical cut.

### 7.5 Cell mass is representation-dependent until read-back is fixed

Counting `CON_0`, `CON_1`, `DUP`, and `ERA` is exact for the current encoding, but it is not automatically a logical notion of matter. η-expansion, choice of application context, box representation, and transient copy nodes all change cell counts.

A defensible typed mass requires a fixed normal representation and a ledger preserved by read-back. Otherwise an encoding optimisation can look like a chemical reaction. The nine-kind bath above is one explicit convention, not a uniquely natural one.

### 7.6 Conservation and free energy are still separate from kinetics

The repository correctly notes that irreversible closed turnover is not detailed balance. The next mistake would be to add nominal reverse arrows without defining their state space and rates. Reverse erasure and reverse copying are nondeterministic graph productions; their multiplicity affects entropy and equilibrium. A Boltzmann factor must be attached to a well-defined state free energy, not to an arbitrary “number of interactions.”

The six-fuel period above supplies the missing chemical-potential drop, but it is still only a minimal kinetic model until forward and reverse channels are implemented over the same typed port graph.

### 7.7 The unseeded typed-soup problem has not been formulated

The current unseeded census is untyped. Simply filtering its outputs with a rank-1 root guard would not sample well-typed MELL proof nets uniformly or even meaningfully. A typed soup needs:

- a generator of valid closed-box nets;
- a distribution over schemes and boxes;
- explicit assembly and disassembly rules;
- transient-process handling;
- a definition of species modulo typed net isomorphism.

Until those are specified, “de novo emergence in typed MELL” is not an experiment with a defined null hypothesis.

### 7.8 The self-audit is strong but still accepts the wrong centre of gravity

`HORSESHIT.md` is unusually candid about hand-coded cubical computation, macro Lean relations, unseeded soups, and irreversibility. Yet the roadmap still gives substantial weight to hash maps, switching performance, larger replicators, and hardware while the core semantic object is absent.

The decisive artifact is small: a typed closed-box arena running six collisions. If that cannot be made to work with a direct port-graph subject-reduction proof, none of the larger claims about a typed metabolism have a foundation.

---

## 8. The smallest decisive implementation target

Without changing the project's broader ambitions, the cleanest target would have these components:

1. **Representation:** the existing packed-port arena, extended with formula IDs on ports, node kinds for the rules above, and a region/body-root field for closed boxes. No auxiliary-door map exists.
2. **Validation:** prevalidate each species recursively, including each closed box. Prove that every local rule preserves validity and that transient `δ/ε` nets read back to the corresponding MELL reduction. Do not run an exponential Danos–Regnier check on every collision.
3. **Collision:** fresh rank-1 instantiation, polarized first-order unification with occurs check, then the typed tensor/par `CALL` construction. Cache scheme-pair MGUs only as an optimisation.
4. **Reduction:** the ten local productions above, with copy/erase traces exposed. No `T_max` is needed as a logical normalisation theorem for valid MELL, although resource limits and implementation safeguards remain useful.
5. **Bath:** all nine structural kinds plus `F/W`; assert every microstep's ledger, not only final macro equality. Record peak working capital and schedule.
6. **Witness:** execute `H B_H`, `H B_K`, both `K` erasures, and the two identity collisions. Compare all products modulo typed net isomorphism and confirm the six-fuel period. Then delete `H` and regenerate it from `B_H`, and delete `B_K` and regenerate it from `K+B_K`.
7. **Negative gates:** reject an open-box payload; reject an occurs-cycle instance; show that root-only typing with untyped `COMM` fails read-back; show that a bath one unit below a declared reserve blocks rather than leaks mass; show that turning off fuel stops the driven period.

Only after that witness should the project compare full open-box lowerings or invest in a massively parallel typed reactor.

## Bottom line

The repository's real achievement is a conserved, hand-designed combinator ecology. The original goal requires a different semantic core. The least expensive honest bridge is **closed-box MELL with rank-1 schemes at the boundary, typed application compiled to ordinary cut, and explicit local copier/eraser processes coupled to a larger bath**. It runs `{H,K,I,!H,!K}` cleanly and exposes exactly why: closed boxes eliminate auxiliary doors, generalised identities avoid accidental open promotion, and three binary contractions per `H` make six driven duplications per period.

If the project wants full MELL, open closures, or optimal sharing, it must accept the additional door/context machinery. If it wants thermodynamic self-maintenance, it must consume fuel rather than merely circulate mass. And if it wants de novo organisations, it must define constructive typed reactions rather than rely on normalisation alone. Those are the framing choices that should precede further engineering.
