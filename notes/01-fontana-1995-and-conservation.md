# Fontana's Linear-Logic Chemistry, Its Reaction Rules, and What Is Conserved

## 1. Primary-Source Audit: What Happened at ECAL '95 and What Was Written Down

### 1.1 The bibliographic check on ECAL '95

In `sources/42-claude-proofs-that-run.md` (Find 1), C. Titus Brown's contemporaneous conference report (`comp.ai.alife` / `comp.ai.genetic`, Message-ID `3ta6n4$nls@gap.cco.caltech.edu`, 1995-07-04) is quoted:

> "Walter Fontana presented some of his work with lambda calculus and proof nets representing chemical reaction nets. My only caution is that I haven't seen references to any published work, and I'd like to look at it in more depth. Could be revolutionary."

Checking this against the primary record establishes why Brown had no published reference in hand despite holding the printed proceedings at the conference entrance:

1. **ECAL '95 proceedings and program.** The proceedings of the Third European Conference on Artificial Life (Granada, Spain, 4–6 June 1995) appeared before the conference as *Advances in Artificial Life*, ed. F. Morán, A. Moreno, J. J. Merelo, and P. Chacón, Lecture Notes in Artificial Intelligence vol. 929, Springer, 1995 (ISBN `3-540-59496-5`, 71 papers including 7 invited surveys). Neither the Springer volume table of contents (`10.1007/3-540-59496-5`) nor Juan J. Merelo's final ECAL '95 Call for Participation and Scientific Program (`comp.ai.alife::3nnhsf$39d@obelix.cica.es`, 1995-04-27) contains a paper by Walter Fontana. Instead, the ECAL '95 program lists Walter Fontana (University of Vienna) as a member of the **Program Committee**, while his Vienna student/collaborator Harald Freund presented a poster (*"Self-maintaining $\lambda$-organizations and analysis via rewrite systems"*, ECAL '95 poster session, cited as ref. `[31]` in Fontana & Buss 1996). Fontana presented his proof-net chemistry orally at Granada without a paper in LNAI 929.
2. **Fontana's complete publication record.** Cross-checking Walter Fontana's curriculum vitae and his official AlChemy bibliography confirms that **no standalone ECAL '95 paper exists**. Between the 1994 $\lambda$-chemistry papers and 1998, the **sole primary text** in which Fontana wrote down the typed $\lambda$-chemistry ("Minimal Chemistry One", MC1) and the linear-logic proof-net chemistry ("Minimal Chemistry Two", MC2) is:
   - **Walter Fontana and Leo W. Buss (1996)**, *"The Barrier of Objects: From Dynamical Systems to Bounded Organizations"*, in *Boundaries and Barriers*, ed. J. Casti and A. Karlqvist, pp. 56–116, Addison-Wesley, Reading, MA, 1996; circulated in full **with its three tutorial and technical appendices** (Appendix A: *$\lambda$-calculus*, Appendix B: *Types*, Appendix C: *Logic background*, including C.3.2 *Proof-nets*, omitted from the Addison-Wesley book) as **IIASA Working Paper WP-96-027** (March 1996, 84 pp., Paper #41 of the Yale Center for Computational Ecology). Notice that WP-96-027 cites both Freund's June 1995 ECAL '95 poster (`[31]`) and Ikegami & Hashimoto's June 1995 ECAL '95 paper (`[46]`, LNAI 929, pp. 234–245), confirming it is the written record of the exact programme presented at Granada.

### 1.2 Primary sources read in full

Every factual and mathematical claim below was checked directly against the following primary texts read in full:

- **Fontana & Buss (1996)**, *The Barrier of Objects: From Dynamical Systems to Bounded Organizations*, IIASA Working Paper WP-96-027, March 1996, pp. 1–84 (full main text plus Appendices A, B, and C, together with visual inspection of Figure 7 on p. 36 and Figure 8 on p. 83).
- **Fontana (1996)**, *"On organization"*, in *The Future of Science Has Begun: Approaches to Artificial Life and Artificial Intelligence*, Fondazione Carlo Erba, vol. 4, pp. 23–40 (digest of the December 1994 Milan and April 1996 Chicago lectures).
- **Fontana & Buss (1994a)**, *"What would be conserved if 'the tape were played twice'?"*, *Proc. Natl. Acad. Sci. USA* 91:757–761.
- **Fontana & Buss (1994b)**, *"'The Arrival of the Fittest': Toward a Theory of Biological Organization"*, *Bull. Math. Biol.* 56:1–64.
- **Lafont (1997)**, *"Interaction Combinators"*, *Information and Computation* 137:69–101 (continuation of Lafont 1990 and Lafont 1995 *"From proof-nets to interaction nets"*, cited by Fontana & Buss 1996 as `[54]`).
- **Brown (1995)**, *"Some personal comments on ECAL'95"*, `comp.ai.alife` / `comp.ai.genetic`, `3ta6n4$nls@gap.cco.caltech.edu`, 1995-07-04, and **Merelo (1995)**, *"ECAL'95 Call for Participation"*, `comp.ai.alife`, `3nnhsf$39d@obelix.cica.es`, 1995-04-27.

Checked via bibliographic index / table of contents or secondary exposition (in Lafont 1997 and WP-96-027 Appendix C.3) rather than full-text primary reading: Springer LNCS/LNAI vol. 929 (*Advances in Artificial Life*, 1995, 71 chapters), Lafont (1995) in *Advances in Linear Logic* (LMS Lecture Note Series 222, pp. 225–247), Danos & Regnier (1989, *Arch. Math. Logic* 28:181–203), Asperti (1993), and Fleury & Retoré (1994).

Also corrected against WP-96-027 (§2.2.3–2.2.4 and Appendix B, pp. 24–27, 67–70): `START.md` notes that Fontana and Buss "pointed at a typed level and did not build it." In fact, they **did** build an unpublished prototype of **MC1** using Damas–Milner polymorphic type inference with `let`-unification (following Mauny's 1995 Caml Light prototype) and observed self-maintaining organizations whose difficulty of emergence depended on the polymorphism of the basis environment $A$. What they **never** implemented was **MC2**, the linear-logic proof-net chemistry (WP-96-027, p. 27: *"unlike MC0 and MC1, MC2 has yet to be implemented"*; p. 34: *"a transcript from a lab notebook recorded well before the first reagents have been mixed"*).

---

## 2. Fontana's Exact Reaction Rules in MC2

Fontana & Buss formulate MC2 in the **one-sided Multiplicative fragment of Linear Logic ($\mathrm{MLL}^-$)** (§2.3.2, equations 5–9, and Appendix C.3.1–C.3.2, pp. 30–37, 81–84), noting in passing (p. 84) that proof-nets extend to `MELL`/`MALL` (`!`, `?`, $\oplus$, $\&$) without writing rules for boxes.

### 2.1 Syntax of molecules (cut-free MLL proof-nets)

Fix a countable set of atomic propositions $\mathcal{A} = \{A, B, C, D, \dots\}$. Formulas of $\mathrm{MLL}^-$ in negation normal form are generated by

$$\phi, \psi \;::=\; X \;\mid\; X^\perp \;\mid\; \phi \otimes \psi \;\mid\; \phi \parr \psi \qquad (X \in \mathcal{A}),$$

with involutive De Morgan linear negation $(\cdot)^\perp$ defined syntactically by:

$$X^{\perp\perp} = X, \qquad (\phi \otimes \psi)^\perp = \phi^\perp \parr \psi^\perp, \qquad (\phi \parr \psi)^\perp = \phi^\perp \otimes \psi^\perp.$$

The one-sided sequent rules (WP-96-027, eqs. 5–6, p. 30 & p. 82) are:

$$\frac{}{\vdash \psi, \psi^\perp}\;\text{identity} \qquad \frac{\vdash \Gamma, \psi \qquad \vdash \Delta, \psi^\perp}{\vdash \Gamma, \Delta}\;\text{cut} \qquad \frac{\vdash \Gamma, \phi \qquad \vdash \Delta, \psi}{\vdash \Gamma, \Delta, \phi \otimes \psi}\;\otimes \qquad \frac{\vdash \Gamma, \phi, \psi}{\vdash \Gamma, \phi \parr \psi}\;\parr$$

In Girard's proof-net representation (Appendix C.3.2, Figure 8, p. 83):
- Every **molecule** $\Pi$ is a **connected, cut-free $\mathrm{MLL}^-$ proof-net** proving a multiset of conclusion formulas $\vdash \psi_1, \dots, \psi_n$ ($n \ge 2$). Each conclusion $\psi_i$ is a **reactive site** ("address" or "plug specification", p. 32).
- Internally, $\Pi$ consists of:
  1. **Atomic identity links (axiom wires)**: undirected edges connecting dual literal occurrences $X \longleftrightarrow X^\perp$ ($X \in \mathcal{A}$). Every literal occurrence in $\Pi$ belongs to exactly one identity link.
  2. **Formula-tree gates**: binary $\otimes$-links and $\parr$-links combining subformulas from those literal leaves down to the root ports $\psi_1, \dots, \psi_n$. Thus the subformula trees $\psi_1, \dots, \psi_n$ partition the gates and literals of $\Pi$ into $n$ regions whose sole cross-region connections are atomic identity wires (WP-96-027, p. 83).
- **Correctness criterion (Danos–Regnier 1989, cited as `[16]`):** A proof-structure $\Pi$ is a valid $\mathrm{MLL}^-$ proof-net iff for every switching $s$ (choosing either the left or right premise edge for each $\parr$-gate while keeping both premise edges of every $\otimes$-gate and every axiom/cut link), the resulting undirected graph $s(\Pi)$ is **connected and acyclic** (a spanning tree).

Fontana actually presents **two distinct reaction rules** in WP-96-027: first the orthodox $\mathrm{MLL}^-$ cut-elimination rule (§2.3.2 & Appendix C.3.2), and second a modified two-product "esterification" rule (Figure 7, §2.3.3, pp. 36–37) designed to obtain $2 \to 2$ stoichiometry.

---

### 2.2 Rule A: Orthodox Proof-Net Cut and Local Cut-Elimination (§2.3.2, eq. 9)

Given two molecules $\Pi_1$ (proving $\vdash \Gamma, \psi_i$) and $\Pi_2$ (proving $\vdash \chi_j, \Delta$) and a pair of chosen conclusion sites $(\psi_i, \chi_j)$:

1. **Reaction condition (specificity & symmetry):** The collision is reactive **if and only if** $\chi_j = \psi_i^\perp$ (exact syntactic duality). Otherwise, the collision is elastic ($\Pi_1 + \Pi_2 \to \Pi_1 + \Pi_2$). Because $(\psi^\perp)^\perp = \psi$, reactivity and outcome are strictly symmetric between $(\Pi_1, \psi_i)$ and $(\Pi_2, \chi_j)$.
2. **Initiation (`cut`):** Connect root port $\psi_i$ of $\Pi_1$ to root port $\psi_i^\perp$ of $\Pi_2$ by a binary `cut` link, forming the unstable transition complex $\Pi_1 \bowtie_{\psi_i} \Pi_2$ with conclusions $\vdash \Gamma, \Delta$.
3. **Completion (`cut-elimination`):** Repeatedly apply the two local graph-rewrite steps until no `cut` link remains:
   - **Multiplicative annihilation ($\otimes/\parr$):**
     $$(\phi_1 \otimes \phi_2) \;\bowtie_{\text{cut}}\; (\phi_1^\perp \parr \phi_2^\perp) \quad\longrightarrow\quad (\phi_1 \bowtie_{\text{cut}} \phi_1^\perp) \;\;,\;\; (\phi_2 \bowtie_{\text{cut}} \phi_2^\perp)$$
     deleting the $\otimes$-gate and the $\parr$-gate and replacing one cut by two cuts on the immediate subformulas.
   - **Atomic wire splice (`ax-cut`):**
     $$(u \stackrel{\text{ax}}{\longleftrightarrow} X) \;\bowtie_{\text{cut}}\; (X^\perp \stackrel{\text{ax}}{\longleftrightarrow} v) \quad\longrightarrow\quad (u \stackrel{\text{ax}}{\longleftrightarrow} v)$$
     (for $u \ne X^\perp$), merging two incident identity wires across the dual literals $X, X^\perp$ into a single identity wire $u \longleftrightarrow v$ and deleting $X, X^\perp$. (In the degenerate closed case where $u$ and $v$ are endpoints of the same single-wire cycle, the two dual axiom wires form a closed loop with zero conclusion ports.)

Every step preserves Danos–Regnier correctness, is strongly confluent (disjoint principal-port redexes commute in one step), and terminates in exactly $\ell(\psi_i) + c(\psi_i)$ steps, where $\ell(\psi_i)$ is the number of literal leaves of $\psi_i$ and $c(\psi_i) = \ell(\psi_i) - 1$ is the number of binary connectives in $\psi_i$. Because $\Pi_1$ and $\Pi_2$ are connected trees under every switching and `cut` joins them by one edge, **Rule A always produces a single connected normal-form proof-net** $\Pi'$ proving $\vdash \Gamma, \Delta$ ($2 \to 1$ stoichiometry).

---

### 2.3 Rule B: Fontana's Figure 7 "Garbage-Retaining / Esterification" Rule (§2.3.3, pp. 36–37)

To mimic double-displacement reactions with two products ($\mathrm{RCO\text{-}OH} + \mathrm{R'O\text{-}H} \to \mathrm{RCOOR'} + \mathrm{H\text{-}OH}$), Fontana exhibits in **Figure 7** (p. 36, with $\Pi_1$ detailed in Figure 8, p. 83) the concrete collision of:

- **Reactant 1 ($\Pi_1$):** proves $\vdash \alpha, \beta, \gamma$, where
  $$\beta = (A \otimes B^\perp) \otimes C, \qquad \alpha = (A^\perp \parr B) \parr (C^\perp \otimes D), \qquad \gamma = D^\perp,$$
  with 4 identity links: $A_\beta \leftrightarrow A^\perp_\alpha$, $B^\perp_\beta \leftrightarrow B_\alpha$, $C_\beta \leftrightarrow C^\perp_\alpha$, and $D_\alpha \leftrightarrow D^\perp_\gamma$.
- **Reactant 2 ($\Pi_2$):** proves $\vdash \beta^\perp, \delta$, where
  $$\beta^\perp = (A^\perp \parr B) \parr C^\perp, \qquad \delta = A \otimes (B^\perp \otimes C),$$
  with 3 identity links: $A^\perp_{\beta^\perp} \leftrightarrow A_\delta$, $B_{\beta^\perp} \leftrightarrow B^\perp_\delta$, and $C^\perp_{\beta^\perp} \leftrightarrow C_\delta$.

Instead of erasing the cut-formula subtrees $\beta$ and $\beta^\perp$, **Fontana's Figure 7 rule** performs a synchronized 2-to-2 cross-splicing of the $\ell(\psi)$ boundary identity links incident to the cut regions $\psi$ (in $\Pi_1$) and $\psi^\perp$ (in $\Pi_2$):

For each corresponding leaf position $k \in \{1, \dots, \ell(\psi)\}$ (ordered by the identical binary tree skeletons of $\psi$ and $\psi^\perp$), where $\psi$'s $k$-th leaf literal $L_k$ is linked by an identity wire in $\Pi_1$ to some external literal $u_k$ ($u_k \leftrightarrow L_k$) and $\psi^\perp$'s $k$-th leaf literal $L_k^\perp$ is linked by an identity wire in $\Pi_2$ to some external literal $v_k$ ($L_k^\perp \leftrightarrow v_k$):

1. **Primary product(s) ($\Pi'_1$):** Splice $u_k \longleftrightarrow v_k$ for all $k = 1, \dots, \ell(\psi)$ (exactly the result of orthodox cut-elimination!). In Figure 7, this yields $\Pi'_1$ proving $\vdash \alpha, \delta, \gamma$ with $A^\perp_\alpha \leftrightarrow A_\delta$, $B_\alpha \leftrightarrow B^\perp_\delta$, $C^\perp_\alpha \leftrightarrow C_\delta$, $D_\alpha \leftrightarrow D^\perp_\gamma$.
2. **Retained byproduct ("water", $\Pi_\eta(\psi)$):** Re-link the detached cut-formula trees $\psi$ and $\psi^\perp$ directly to one another via $L_k \longleftrightarrow L_k^\perp$ for all $k = 1, \dots, \ell(\psi)$, forming the canonical $\eta$-expanded identity proof-net $\Pi_\eta(\psi)$ proving $\vdash \psi, \psi^\perp$ (in Figure 7, $\vdash \beta, \beta^\perp$, drawn as $\beta\text{---}\beta^\perp$).

Thus Fontana's Figure 7 rule is the exact $2 \to 2$ transformation:

$$\Pi_1(\vdash \Gamma, \psi) \;+\; \Pi_2(\vdash \psi^\perp, \Delta) \quad\longrightarrow_{\text{Fig. 7}}\quad \mathrm{cutElim}(\Pi_1, \Pi_2; \psi)(\vdash \Gamma, \Delta) \;+\; \Pi_\eta(\psi)(\vdash \psi, \psi^\perp)$$

*(Edge case — internal identity links inside the cut-formula: in Figure 7 every leaf of $\beta$ and $\beta^\perp$ links externally into $\Gamma$ or $\Delta$. More generally, a valid $\mathrm{MLL}^-$ proof-net can link two leaves inside the same conclusion, e.g. $L(\vdash A \parr A^\perp)$ cut against $K(\vdash A^\perp \otimes A, A, A^\perp)$. Because both reactants satisfy Danos–Regnier switching acyclicity, alternating paths across the decomposed atomic cuts can never form a closed 0-port cycle — any such cycle would survive in a switching of the cut net — so orthodox cut-elimination suppresses all $2\ell(\psi)$ cut-leaves cleanly and leaves $L_{\text{ax}}(\Pi_1) + L_{\text{ax}}(\Pi_2) - \ell(\psi)$ external identity links. Pairing that orthodox path-composed primary product with the canonical $\eta$-identity $\Pi_\eta(\psi)(\vdash \psi, \psi^\perp)$ preserves Danos–Regnier correctness, exact atom-link counts, and the $\eta$-identity absorption law even when $\psi$ or $\psi^\perp$ contains internal links, whereas attempting to preserve internal links inside the detached byproduct violates switching correctness.)*

### 2.4 Assessing Footnote 7: `MIX`, Resource Separation, and Terminal $\otimes$-Cleavage

In Footnote 7 (WP-96-027, pp. 36–37), Fontana notes that Figure 7's rule cannot reverse via `cut` and only performs substitutions of whole formula regions; he then writes of $\mathrm{MLL} + \mathrm{MIX}$ (`[2, 16, 25]`):

> "A variant of linear logic, known as linear logic with MIX (direct logic) [2, 16, 25], readily permits both connected and disconnected proofs, and may be employed in generating multiple products. This attribution, however, purchases its power at the cost of (i) losing a strict control over weakening (and, thereby, a relaxation of strict resource accounting), as well as (ii) a far greater complexity in implementing cut-elimination."

Weighing (i) and (ii) carefully separates what is right in Fontana's instinct from what is technically inaccurate:

1. **On (i), $\mathrm{MIX}_2$ adds zero weakening of *atoms*, but genuinely weakens *separation* ($A \otimes B \vdash A \parr B$).** Literally speaking, binary mix $\frac{\vdash \Gamma \quad \vdash \Delta}{\vdash \Gamma, \Delta}$ (without nullary $\mathrm{MIX}_0: \vdash$ or affine weakening $\frac{\vdash \Gamma}{\vdash \Gamma, \phi}$) neither erases nor duplicates formulas: every literal occurrence remains paired $1$-to-$1$ in an atomic identity wire $X \leftrightarrow X^\perp$. However, Fontana's broader complaint ("a relaxation of strict resource accounting") *does* have logical bite: $\mathrm{MIX}_2$ makes $A \otimes B \multimap A \parr B$ provable, collapsing the distinction between independent co-presence ($\otimes$) and entangled disjunction ($\parr$).
2. **On (ii), local cut-elimination in $\mathrm{MLL}_{\mathrm{MIX}}$ is identical, not harder.** Local cut-elimination on $\mathrm{MLL}_{\mathrm{MIX}}$ proof-nets uses the **exact same two local rules** ($\otimes/\parr$ annihilation and atomic wire-splicing) as $\mathrm{MLL}^-$, and Danos–Regnier correctness is *simpler* (dropping connectedness and requiring only switching acyclicity). In $\mathrm{MLL}_{\mathrm{MIX}}$, a connected proof-net $\Pi_{\text{split}}(\vdash A, B, A^\perp \parr B^\perp)$ cut against a pure-$\mathrm{MLL}^-$ proof-net $\Pi_{\text{pair}}(\vdash A \otimes B, A^\perp, B^\perp)$ reduces by standard cut-elimination to two disconnected component molecules $(\vdash A, A^\perp) + (\vdash B, B^\perp)$ without garbage retention.
3. **Terminal $\otimes$-cleavage without `MIX`.** In Figure 7, Fontana wrote multiple products as a comma-separated sequent $\vdash \alpha, \delta, \gamma$ — which in one-sided linear logic means $\alpha \parr \delta \parr \gamma$ (*entangled* disjunction), whereas independent co-present products correspond to $\otimes$ (cf. WP-96-027 p. 78, $\text{dollar} \otimes \text{dollar} \multimap \text{soda} \otimes \text{chocolate}$). For any cut-free proof-net with a **single** conclusion $\vdash C \otimes D$ (no side-context $\Gamma$), the terminal $\otimes$-gate is trivially a cut-vertex whose removal disconnects the proof-net into disjoint cut-free proofs $\Pi_C(\vdash C)$ and $\Pi_D(\vdash D)$ (since any cross-wire between $C$ and $D$ would form a cycle with the root $\otimes$-gate, which keeps both edges in every switching). Note that WP-96-027 §2.3 informally requires molecules to carry $n \ge 2$ conclusions so each molecule retains multiple reactive sites; single-conclusion $\vdash C \otimes D$ arises either on closed $1$-conclusion $\mathrm{MLL}^-$ theorems such as $\vdash (A \parr A^\perp) \otimes (B \parr B^\perp)$ or after saturating all inputs of an intuitionistic $\mathrm{MELL}$ catalyst $A_1 \otimes \dots \otimes A_k \multimap C \otimes D$.

---

## 3. What Is Conserved: Exact Theorems Across the Three Regimes

To answer the second half of the problem — *what is conserved, why untyped application has no mass, why pure MLL / Figure 7 over-constrains a closed flask to death, and how interaction nets paid from a finite bath conserve mass while permitting metabolism and template replication* — we prove three exact theorems (mechanized in `lean/Alchemy/Conservation.lean`).

### Theorem 1 (Invariants and Monotonic Extinction of Closed MLL / $\mathrm{MLL}_{\mathrm{MIX}}$ Vessels under Rule A)

Consider a closed vessel of finite cut-free $\mathrm{MLL}^-$ or $\mathrm{MLL}_{\mathrm{MIX}}$ proof-nets reacting solely by binary `cut` followed by orthodox `cut-elimination` (consuming the two colliding molecules and returning all connected components of the cut-free normal form, discarding any 0-port closed loops).

1. **Exact topological invariants:**
   - For every formula equivalence class $\{\psi, \psi^\perp\}$ ($\psi \ne \psi^\perp$, which always holds in $\mathrm{MLL}^-$), the **net conclusion charge**
     $$Q(\psi) \;=\; \#\{\text{open conclusion ports of formula }\psi\} \;-\; \#\{\text{open conclusion ports of formula }\psi^\perp\} \;\in\; \mathbb{Z}$$
     is strictly conserved ($\Delta Q(\psi) = 0$) in every reaction, because `cut` consumes one $\psi$ and one $\psi^\perp$ while cut-elimination leaves all uncapped conclusion ports untouched.
   - The **multiplicative gate-asymmetry**
     $$J \;=\; G_\otimes - G_\parr \;\in\; \mathbb{Z}$$
     (total $\otimes$-gates minus total $\parr$-gates across all molecules) is strictly conserved ($\Delta J = 0$), because every $\otimes/\parr$ annihilation destroys one $\otimes$-gate and one $\parr$-gate simultaneously.
2. **Strict Lyapunov decay (impossibility of closed-vessel self-maintenance):**
   Define the total structural size of the vessel $S = L_{\text{ax}} + G_\otimes + G_\parr \in \mathbb{N}$ and total open conclusion ports $F = \sum_M |\text{concl}(M)|$. Every reactive collision on a cut-formula $\psi$ with $\ell(\psi) \ge 1$ literal leaves and $c(\psi) = \ell(\psi) - 1 \ge 0$ binary connectives strictly decreases both $F$ and $S$:
   $$\Delta F \;=\; -2, \qquad \Delta S \;\le\; -\ell(\psi) - 2c(\psi) \;=\; -(3\ell(\psi) - 2) \;\le\; -1$$
   (with equality when no closed loop is discarded, and strictly steeper drop if a 0-port loop is discarded). Consequently, **from any initial state $(S_0, F_0)$, at most $\min(S_0, \lfloor F_0 / 2 \rfloor)$ reactive collisions can ever occur before the vessel reaches an inert state.**

---

### Theorem 2 (Conservation and "Water-Lock" Freezing of Fontana's Figure 7 Rule)

Consider a closed vessel of $N$ cut-free $\mathrm{MLL}^-$ proof-nets reacting via Fontana's Figure 7 rule (§2.3), where all boundary identity links of cut-formulas connect to literals outside the cut-formula itself (as in Figure 7, i.e. cut-formulas are not already internally self-linked components).

1. **Exact conservation of literals, gates, and conclusion multiset:**
   - For every atom $X \in \mathcal{A}$, the number of $X \leftrightarrow X^\perp$ identity links $L_{\text{ax}}(X)$ is strictly conserved ($\Delta L_{\text{ax}}(X) = 0$).
   - Both $G_\otimes$ and $G_\parr$ are individually conserved ($\Delta G_\otimes = 0$, $\Delta G_\parr = 0$).
   - The global multiset of conclusion formulas $\biguplus_{m=1}^N \text{concl}(\Pi_m)$ is strictly conserved, and the molecule count $N$ is constant ($2 \to 2$).
2. **Identity absorption and $\le N$ water-lock:**
   Let $\Pi_\eta(\psi)$ denote the canonical $\eta$-expanded identity proof-net proving $\vdash \psi, \psi^\perp$ (where the $k$-th leaf $L_k$ of $\psi$ links directly to the $k$-th leaf $L_k^\perp$ of $\psi^\perp$).
   - **($\eta$-Identity Lemma):** Colliding $\Pi_\eta(\psi)$ at $\psi$ (or $\psi^\perp$) with any molecule $\Pi(\vdash \psi^\perp, \Delta)$ (or $\vdash \psi, \Delta$) under Figure 7's rule is an **exact multiset no-op**: it yields $\{\Pi, \Pi_\eta(\psi)\}$ unchanged.
   - **(Monotonic Water Accumulation):** Let $N_\eta \in \{0, \dots, N\}$ count how many molecules in the vessel are $\eta$-identities of the form $\Pi_\eta(\phi)$ for any formula $\phi$. In **every** collision that changes the state of the vessel, neither reactant is an $\eta$-identity, while the second product **is** $\Pi_\eta(\psi)$; hence
     $$\Delta N_\eta \;\in\; \{+1, +2\}.$$
   Therefore, **at most $N$ state-changing reactions can ever occur in a closed $N$-molecule vessel under Fontana's Figure 7 rule**, after which every remaining reactive pair is a catalytic no-op with "water" $\Pi_\eta(\psi)$.

*Moral of Theorems 1 and 2:* Pure $\mathrm{MLL}^-$ without exponentials has no constructive engine in a closed vessel. Rule A burns every cut-formula into nothing ($\Delta S \le -1$); Rule B locks every cut-formula into unbreakable $\Pi_\eta(\psi)$ tautologies ($\Delta N_\eta \ge +1$).

---

### Theorem 3 (Port-Cell Identity and Exact Mass Conservation in Finite-Bath Interaction Combinators)

Now pass to Lafont's universal Interaction Combinators (or polarized $\mathrm{MELL}$ proof-nets lowered to combinators) with **two constructor labels** $\gamma_0$ (`CON_0`, abstraction / $\parr$-receptor, arity 2) and $\gamma_1$ (`CON_1`, tensor / $\otimes$-pair, arity 2), **one duplicator** $\delta$ (`DUP`, exponential contraction / box-copying, arity 2), and **one eraser** $\epsilon$ (`ERA`, weakening, arity 0), coupled to a **finite monomer bath**

$$\vec{B} \;=\; (B_{\gamma_0},\, B_{\gamma_1},\, B_\delta,\, B_\epsilon) \;\in\; \mathbb{N}^4.$$

#### 3.1 The Reduced-Net Port-Cell Topological Identity

Let $G$ be any reduced net (no principal-to-principal cuts), with cell counts $(n_{\gamma_0}, n_{\gamma_1}, n_\delta, n_\epsilon)$, $F_{\text{prin}}$ free ports wired to a cell's principal port, $F_{\text{aux}}$ free ports wired to a cell's auxiliary port, $w_{\text{pa}}$ internal principal-to-auxiliary wires, and $w_{\text{aa}}$ internal auxiliary-to-auxiliary wires. Partitioning all principal ports and all auxiliary ports gives

$$n_{\gamma_0} + n_{\gamma_1} + n_\delta + n_\epsilon \;=\; w_{\text{pa}} + F_{\text{prin}}, \qquad 2(n_{\gamma_0} + n_{\gamma_1} + n_\delta) \;=\; w_{\text{pa}} + 2 w_{\text{aa}} + F_{\text{aux}}.$$

Eliminating $w_{\text{pa}}$ yields the **Port-Cell Identity** holding for every reduced net:

$$\boxed{\; n_{\gamma_0} + n_{\gamma_1} + n_\delta - n_\epsilon \;=\; 2 w_{\text{aa}} + F_{\text{aux}} - F_{\text{prin}} \;}$$

For any **1-port active package** ($F_{\text{prin}} = 1, F_{\text{aux}} = 0$), $n_{\gamma_0} + n_{\gamma_1} + n_\delta - n_\epsilon = 2 w_{\text{aa}} - 1$ is always odd, and for any **$\delta$-free package** ($n_\delta = 0$), the number of internal auxiliary-to-auxiliary wires is uniquely fixed by its cell counts:

$$w_{\text{aa}} \;=\; \frac{n_{\gamma_0} + n_{\gamma_1} - n_\epsilon + 1}{2}.$$

#### 3.2 Exact Bath-Balanced Microscopic Rules

Every interaction rule between principal-port-connected cells, together with collision (`APP`) and top-level tensor dissociation (`CLEAVE`), exchanges cells conservatively with $\vec{B}$:

| Microscopic event | Graph transition | Bath precondition | Bath update $(\Delta B_{\gamma_0}, \Delta B_{\gamma_1}, \Delta B_\delta, \Delta B_\epsilon)$ |
| :--- | :--- | :--- | :--- |
| **`APP`** (collision of $A, B$) | $\gamma_0(\text{prin}\to A, \text{aux}_1\to B, \text{aux}_2\to \text{root})$ | $B_{\gamma_0} \ge 1$ | $(-1,\; 0,\; 0,\; 0)$ |
| **`ANNI-γ0`** ($\gamma_0 \bowtie \gamma_0$) | splice $(a_1 \sim b_1,\; a_2 \sim b_2)$ | none | $(+2,\; 0,\; 0,\; 0)$ |
| **`ANNI-γ1`** ($\gamma_1 \bowtie \gamma_1$) | splice $(a_1 \sim b_1,\; a_2 \sim b_2)$ | none | $(0,\; +2,\; 0,\; 0)$ |
| **`ANNI-δ`** ($\delta \bowtie \delta$) | splice $(a_1 \sim b_1,\; a_2 \sim b_2)$ | none | $(0,\; 0,\; +2,\; 0)$ |
| **`COMM-γ0,γ1`** ($\gamma_0 \bowtie \gamma_1$) | $K_{2,2}$ of $2\gamma_0 + 2\gamma_1$ | $B_{\gamma_0} \ge 1 \land B_{\gamma_1} \ge 1$ | $(-1,\; -1,\; 0,\; 0)$ |
| **`COMM-γ0,δ`** ($\gamma_0 \bowtie \delta$) | $K_{2,2}$ of $2\gamma_0 + 2\delta$ | $B_{\gamma_0} \ge 1 \land B_\delta \ge 1$ | $(-1,\; 0,\; -1,\; 0)$ |
| **`COMM-γ1,δ`** ($\gamma_1 \bowtie \delta$) | $K_{2,2}$ of $2\gamma_1 + 2\delta$ | $B_{\gamma_1} \ge 1 \land B_\delta \ge 1$ | $(0,\; -1,\; -1,\; 0)$ |
| **`ERAS-γ0`** ($\gamma_0 \bowtie \epsilon$) | $2\epsilon$ on $(a_1, a_2)$ | $B_\epsilon \ge 1$ | $(+1,\; 0,\; 0,\; -1)$ |
| **`ERAS-γ1`** ($\gamma_1 \bowtie \epsilon$) | $2\epsilon$ on $(a_1, a_2)$ | $B_\epsilon \ge 1$ | $(0,\; +1,\; 0,\; -1)$ |
| **`ERAS-δ`** ($\delta \bowtie \epsilon$) | $2\epsilon$ on $(a_1, a_2)$ | $B_\epsilon \ge 1$ | $(0,\; 0,\; +1,\; -1)$ |
| **`VOID`** ($\epsilon \bowtie \epsilon$) | $\emptyset$ | none | $(0,\; 0,\; 0,\; +2)$ |
| **`CLEAVE`** (root $\gamma_1(P_1, P_2)$, $P_1 \perp P_2$) | split into $P_1 + P_2$ | $P_1, P_2$ disconnected | $(0,\; +1,\; 0,\; 0)$ |

*(Note: in the pure $\lambda$/MELL fragment where $\gamma_0$ represents $\lambda/\parr$ and $\gamma_1$ represents $\otimes$, $\gamma_0 \bowtie \gamma_1$ can alternatively be treated as an irreducible type mismatch / elastic abort rather than commuting; both variants strictly conserve $\vec{M}$! In fact, making $\gamma_0 \bowtie \gamma_1$ an elastic mismatch enforces that $\lambda$-application `APP` only reduces against $\gamma_0$-abstractions or $\delta/\epsilon$, never nonsensically commuting an argument into both halves of a tensor pair!)*

#### 3.3 Exact 4-Vector Mass Conservation and Endogenous Genotype/Phenotype Split

1. **Four conserved atomic masses:** Under every transition in the table above (and under transactional rollback to $A + B$ whenever any bath precondition fails, a step budget $T_{\max}$ is exceeded, an irreducible cut $\gamma_0 \bowtie \gamma_1$ arises, or a vicious circle of cells remains), the four total inventories
   $$M_k \;=\; B_k \;+\; \sum_{P \in \text{flask}} n_k(P) \qquad (k \in \{\gamma_0, \gamma_1, \delta, \epsilon\})$$
   are **exact invariants** ($\Delta M_k = 0$).
2. **Exact stoichiometry of template duplication ($\Delta + M \to M + M$):**
   Let $\Delta = \gamma_0(\text{aux}_1 \to \delta,\; \text{aux}_2 \to \gamma_1)$ with $\delta.\text{aux}_i \leftrightarrow \gamma_1.\text{aux}_i$ ($n_{\gamma_0}=1, n_{\gamma_1}=1, n_\delta=1, n_\epsilon=0$), and let $M$ be any reduced $\delta$-free package with $(a_0, a_1, 0, e)$ cells. By the Port-Cell Identity, $w_{\text{aa}}(M) = \frac{a_0 + a_1 - e + 1}{2}$, so reducing $\text{app}(\Delta, M)$ fires:
   - $1$ `APP` ($-1\,\gamma_0$), $1$ `ANNI-γ0` ($+2\,\gamma_0$),
   - $a_0$ `COMM-γ0,δ` ($-a_0\,\gamma_0, -a_0\,\delta$) and $a_1$ `COMM-γ1,δ` ($-a_1\,\gamma_1, -a_1\,\delta$),
   - $e$ `ERAS-δ` ($+e\,\delta, -e\,\epsilon$),
   - $w_{\text{aa}}(M)$ `ANNI-δ` ($+2 w_{\text{aa}}(M)\,\delta = +(a_0 + a_1 - e + 1)\,\delta$),
   - followed by $1 + 2a_1'$ `CLEAVE` steps (at least $+1\,\gamma_1$ for the outer $\gamma_1(M, M)$, assuming $M$ is already cleaved at its own root so $M$'s root is not a cleavable $\gamma_1$).
   Summing the bath ledger gives the **exact net reaction**:
   $$\Delta \;+\; M \;+\; (a_0 - 1)\,\gamma_{0,\text{bath}} \;+\; a_1\,\gamma_{1,\text{bath}} \;+\; e\,\epsilon_{\text{bath}} \;\longrightarrow\; M \;+\; M \;+\; \gamma_{1,\text{bath}} \;+\; \delta_{\text{bath}},$$
   requiring **catalytic $\delta$-working capital** $\max_{t} (-\delta B_\delta(t)) \le a_0 + a_1$ during reduction before refunding $+1\,\delta$ at completion.
3. **Why trivial replicators vanish ($\delta \bowtie \delta \to \text{ANNI}$) and genomes appear:**
   - The $\lambda$-identity $I = \gamma_0(\text{aux}_1 \leftrightarrow \text{aux}_2)$ ($1\,\gamma_0$) satisfies $I + M \to M + \gamma_{0,\text{bath}}$ ($2 \to 1$ coalescence, **destroying** $I$ into the bath rather than replicating!).
   - Colliding $\Delta + \Delta$ fails to replicate $\Delta$ because $\Delta$ contains $\delta$, and $\delta \bowtie \delta$ **annihilates** rather than duplicating (Lafont 1997, §2.5).
   - By Lafont's Code-and-Decoder construction (§2.6), any $\delta$-bearing enzyme $E$ (with $k$ occurrences of $\delta$) admits a **$\delta$-free genetic code** $!E$ (built purely from $\gamma_0, \gamma_1, \epsilon$, hence faithfully copyable by $\Delta$ using bath monomers!) and a **decoder** $D_k$ (containing $k$ occurrences of $\delta$) such that $D_k + !E \to E$. Self-maintenance in the conserved bath therefore requires a **genuine multi-species metabolic/genetic cycle** coupling passive $\delta$-free templates, active $\delta$-bearing decoders/copiers, and catabolic recycling of bath monomers.

---

## 4. Concrete Data Structures, Costs, and Failure Modes

To implement the conserved-bath reactor cleanly without pointer chasing or per-collision heap churn:

### 4.1 Data structures

1. **Packed Port (`Port = u32`):**
   `node_id = port >> 2` (up to $2^{30}$ cells per arena), `slot = port & 3` (`0` = principal port, `1` = auxiliary 1, `2` = auxiliary 2; `u32::MAX` = sentinel `NONE`).
2. **Flat Cell Arena (`NetArena`):**
   - `kind: Vec<u8>` (`0 = Free`, `1 = Con0`, `2 = Con1`, `3 = Dup`, `4 = Era`, `5 = RootCap` — a 1-port boundary sentinel whose slot `0` holds the package root wire).
   - `ports: Vec<[Port; 3]>` (`12` bytes/cell; `ports[c][s]` stores the opposite `Port` across the wire, maintaining the involution `opp(opp(p)) == p` in $O(1)$ without variable-substitution scans).
   - `free_list: Vec<u32>` for $O(1)$ cell reuse inside the scratch workspace.
   - Memory footprint: **13 bytes per live cell** (`16` bytes aligned). A molecule of $64$ cells occupies $1\text{ KB}$; a flask of $10^5$ molecules of mean size $32$ cells occupies $\approx 51\text{ MB}$ (and $10^8$ molecules $\approx 50\text{ GB}$, fitting in a single GPU / workstation arena).
   - **Active-Pair Queue (`VecDeque<(u32, u32)>`):**
   Every wire connection `link(p, q)` checks `(p & 3) == 0 && (q & 3) == 0 && kind[p>>2] <= 4 && kind[q>>2] <= 4` in $O(1)$ and pushes `(p >> 2, q >> 2)` directly onto the worklist. By Lafont's Proposition 1 (strong confluence), any pop order that stays within the bath reaches the exact same reduced net in the exact same number of steps and exact same final bath ledger! *(Subtlety on peak bath barrier: while final $\Delta \vec{B}$ is schedule-invariant, intermediate peak $\delta/\gamma/\epsilon$ borrowing depends **both** on draining refunds eagerly and on which `COMM` debit fires first! Using a **two-bucket priority queue** that always drains Bath-Refunding rules (`ANNI-*`, `VOID`) before firing Bath-Consuming rules (`ERAS-*`, `COMM-*`) strictly dominates non-eager schedules, but two `COMM` choices can still expose future refunds at different rates: for $\Delta$ colliding with the 5-cell $\delta$-free template $M = \gamma_0(I, \gamma_0(I, I))$ in bath $(4, 0, 2, 0)$, crossing the left $I$ before $\gamma_0(I, I)$ peaks at $2$ borrowed $\delta$'s and commits, whereas crossing $\gamma_0(I, I)$ first demands a $3$rd $\delta$ before any `ANNI-δ` fires and aborts. Deterministic FIFO tie-breaking inside `spend_q` therefore makes the finite-bath transition function completely reproducible.)*
4. **Canonical Species Key (`CanonNet` + `u64` / `[u8; 32]` hash):**
   By Lafont's Proposition 2, every connected reduced 1-port package has a canonical deterministic traversal starting from its single free port (entering each reached cell at a known slot `s_in`, assigning it pre-order index `0..m-1`, and traversing the remaining slots `(s_in + 1) % arity`, `(s_in + 2) % arity`). Recording `(kind, entry_slot)` per cell and `(target_preorder_id, target_slot)` per wire produces a **complete isomorphism invariant** in **$O(m)$ time** and $16 m$ bytes! That canonical byte string keys the flask's species table (`HashMap<CanonNet, SpeciesEntry>`) so concentrations, reaction DAGs, and algebraic closures are exact modulo graph isomorphism (generalizing Fontana's $\alpha$-standardization in $O(m)$ time).
5. **Flask Population Sampler (`Flask`):**
   - `molecules: Vec<SpeciesId>` (flat array of length $N_{\text{mol}}$ for $O(1)$ uniform random collision sampling by index, swap-removing consumed reactants and pushing cleaved products in $O(1)$).
   - `bath: [u64; 4]` (`[B_con0, B_con1, B_dup, B_era]`) + `initial_mass: [u64; 4]` checked by debug/invariant assertion `bath + sum(mol_cells) == initial_mass` after **every** reaction.
   - Optional **MELL Port Type Table**: formulas interned in a hash-consed DAG (`FormulaId = u32`, `Atom(u16) | NegAtom(u16) | Var(u16) | Tensor(u32, u32) | Par(u32, u32) | Bang(u32) | WhyNot(u32)`), checked on collision by linear-time DAG unification ($O(|\psi|)$) before `APP`/`CUT`.

### 4.2 Algorithmic costs

- **Collision sampling:** $O(1)$ (two uniform indices $i \ne j$ in `0..molecules.len()`).
- **Scratch setup:** $O(|A| + |B|)$ memcpy into reusable thread-local `ScratchArena`.
- **Single rewrite step:** $O(1)$ (at most $4$ cells allocated in `COMM`, $8$ port writes, $O(1)$ bucket push/pop, $O(1)$ bath ledger update).
- **Reduction of $k$ interactions:** $O(|A| + |B| + k)$, bounded by `max_steps` ($T_{\max}$) and bounded in memory by the bath itself ($|C_t| \le M_{\gamma_0} + M_{\gamma_1} + M_\delta + M_\epsilon$, so **finite mass automatically bounds space** without an arbitrary character cap!).
- **Root $\otimes$-cleavage (`CLEAVE`) & canonicalization:** $O(|C_{\text{nf}}|)$ single linear DFS per connected component.

### 4.3 Failure modes and how each is handled

1. **Bath starvation (`BathExhausted`):** A `COMM` or `ERAS` step needs a monomer with $B_k + \delta B_k = 0$ even after draining all available `ANNI`/`VOID` refunds in the refunding bucket. *Handling:* Transactional abort in $O(1)$ — discard scratch arena, leave reactants $A, B$ and $\vec{B}$ untouched (elastic collision).
2. **Irreducible cut (`TypeMismatch`, e.g. $\gamma_0 \bowtie \gamma_1$ when $\lambda$ meets $\otimes$):** A principal-to-principal pair has no rule. *Handling:* Transactional elastic abort (reactants bounce off intact).
3. **Non-termination (`StepBudgetExceeded`):** Untyped combinators admit finite-mass oscillations (e.g. Lafont's 4-step cycle in Figure 3, which alternates `COMM` and `ANNI` using $+1/-1$ bath monomers forever!). *Handling:* Cap steps at $T_{\max}$; on overflow, transactional elastic abort with zero mass leak.
4. **Vicious circles & closed wire loops (`ViciousCircle`):** Reduction can terminate with $0$ active cuts while still violating Lafont reducedness in three ways: (i) a 0-cell closed wire loop (which carries $0$ combinator cells and vanishes cleanly under port-endpoint splicing), (ii) a disconnected closed cycle of $\ge 1$ cells ($c_1.\text{prin} \to c_2.\text{aux}, c_2.\text{prin} \to c_1.\text{aux}$, detected by `visited_cells < live_cells`), or (iii) a positive-length principal cycle **reachable via auxiliary ports from the root** (e.g. $r.\text{prin} \to \text{root},\; r.\text{aux}_1 \leftrightarrow c.\text{aux}_2,\; r.\text{aux}_2 \leftrightarrow e.\text{prin},\; c.\text{prin} \leftrightarrow c.\text{aux}_1$). Silently dropping cells in (ii) or accepting (iii) would violate mass conservation or reducedness. *Handling:* Check **both** `visited_cells == live_cells` and that following slot `0` (principal port) from every cell in every candidate product reaches `RootCap` in $\le m$ hops; any violation triggers a transactional elastic abort with zero mass leak.
5. **Polymer condensation / monomer lockup:** If anabolism (`APP` without `CLEAVE`) outpaces catabolism, molecules could condense into few giant nets and drain $N_{\text{mol}} \to 1$ or drain $\vec{B} \to 0$. *Handling:* Measure empirically first! And because $\vec{M}$ is strictly conserved, optional reversible thermal hydrolysis (e.g. spontaneous root-bond reversal or collision with bath monomer radicals at small rate $k_{\text{hyd}}$) can be tested explicitly as a controlled physical parameter — never hidden inside the evaluator.
