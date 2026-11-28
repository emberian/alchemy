# Self-Maintaining Organisations and the Mass-Action Survival Phase Transition in a Conserved Bath

## 1. Parity and Small-Species Census of 1-Root Combinator Packages

In the 4-species interaction-combinator reactor (`src/inet.rs`, `src/flask.rs`), every molecule in the soup is a canonical, connected, cut-free, vicious-circle-free 1-root package over the alphabet $\{\gamma_0, \gamma_1, \delta, \epsilon\}$ (`CON_0`, `CON_1`, `DUP`, `ERA`).

### Proposition 1 (Odd-Cell Parity Law)
Every reduced 1-root package $P$ with cell counts $(n_{\gamma_0}, n_{\gamma_1}, n_\delta, n_\epsilon)$ has an **odd** total number of combinator cells:
$$n_{\gamma_0} + n_{\gamma_1} + n_\delta + n_\epsilon \;\equiv\; 1 \pmod 2.$$

*Proof.* Every binary cell ($\gamma_0, \gamma_1, \delta$) has $3$ ports and every nullary cell ($\epsilon$) has $1$ port, while the boundary `RootCap` contributes $1$ port. Since internal and root wires form a perfect matching on all ports,
$$3(n_{\gamma_0} + n_{\gamma_1} + n_\delta) + n_\epsilon + 1 \;\equiv\; 0 \pmod 2 \quad\Longrightarrow\quad n_{\gamma_0} + n_{\gamma_1} + n_\delta + n_\epsilon \;\equiv\; 1 \pmod 2. \quad\square$$

Exhaustive port-matching enumeration modulo our $O(m)$ root-first canonicalizer (`alchemy enumerate`, `enumerate_reduced_packages(3, true)`) confirms Proposition 1 directly:
- **1 cell:** **4** canonical non-cleavable species: the eraser $E = \epsilon$ (`[0,0,0,1]`), the $\lambda$-identity $I = \gamma_0(x,x)$ (`[1,0,0,0]`), the self-wired $\gamma_1$ loop $R_{\gamma_1} = \gamma_1(x,x)$ (`[0,1,0,0]`), and the self-wired duplicator radical $R_\delta = \delta(x,x)$ (`[0,0,1,0]`).
- **2 cells:** **0** species (excluded by parity).
- **3 cells:** **446** canonical non-cleavable species (including $K = \lambda x.\lambda y.x$, $F = \lambda x.\lambda y.y$, the bare template duplicator $\Delta = \gamma_0(\delta(x,y), \gamma_1(x,y))$, the $\gamma_1$-free duplicator module $Q = \gamma_0(\delta(x,y), \gamma_0(x,y))$, and the $\delta$-recruiter $\mathrm{Amp}_\delta = \gamma_0(\gamma_1(x,y), \gamma_1(x,y))$).

---

## 2. Two Regimes of Self-Maintenance: Polarity-Strict vs. Full Lafont Commutation

Running the reactor exposes an exact structural boundary determined by whether $\gamma_0 \bowtie \gamma_1$ is treated as an irreducible polarity clash (`commute_con0_con1 = false`) or commutes via $K_{2,2}$ (`commute_con0_con1 = true`).

### 2.1 Polarity-strict regime (`commute_con0_con1 = false`): Substrate-specific Von Neumann closure

If Lafont's genetic code $!\pi$ is built with a bare $\gamma_0$ spine, placing $!\pi$ in operator position (`app(!π, X)`) fires `ANNI-γ0` and consumes genomes as functions, causing rapid polymer condensation (`2 -> 1` coalescence).

Wrapping every genome's spine root in the **2-cell non-cleavable $\gamma_1$ guard**
$$G(X) \;=\; \gamma_1\bigl(x,\; \gamma_0(x, X)\bigr)$$
and equipping both the **7-cell ribosome** $D_1$ (`[5, 1, 1, 0]`, `Package::decoder_for_dups(1)`) and the **9-cell guarded polymerase** $P_{\text{copy}}$ (`[4, 4, 1, 0]`, `Package::guarded_polymerase()`) with the matching 2-cell $\gamma_1$ receptor $\gamma_1(x, \gamma_0(x, \dots))$ yields endogenous **substrate specificity** without external type tags:

1. **Passivity of DNA:** Every collision $!\pi + Y$ with a genome in operator position hits $\gamma_0 \bowtie \gamma_1$ at step 1 (`APP` vs. $G$) and bounces elastically.
2. **Enzyme–enzyme non-cannibalism:** Every collision among $\{P_{\text{copy}}, D_1\}$ ($P_{\text{copy}} + P_{\text{copy}}$, $P_{\text{copy}} + D_1$, $D_1 + P_{\text{copy}}$, $D_1 + D_1$) hits $\gamma_1 \bowtie \gamma_0$ at step 2 (`ug` vs. `lam`) and bounces elastically.
3. **Exact 4-species closure ($S \circ S = S$):** Across all $4 \times 4 = 16$ ordered pairs of $S = \{P_{\text{copy}}, D_1, !P_{\text{copy}}, !D_1\}$, the **only** reactive channels are:
   $$P_{\text{copy}} + !P_{\text{copy}} \;\longrightarrow\; 2\,!P_{\text{copy}}, \qquad P_{\text{copy}} + !D_1 \;\longrightarrow\; 2\,!D_1,$$
   $$D_1 + !P_{\text{copy}} \;\longrightarrow\; P_{\text{copy}}, \qquad D_1 + !D_1 \;\longrightarrow\; D_1.$$
   `CombinatorFlask::analyze_organisation` verifies `is_algebraically_closed == true`, `is_self_maintaining == true`, `leaked_products = []`, and `unproduced_in_set = []`. Dissolving $100\%$ of live $P_{\text{copy}}$ back into bath monomers (`dissolve_species_to_bath`) is repaired endogenously by $D_1 + !P_{\text{copy}} \to P_{\text{copy}}$, whereas dissolving $100\%$ of $D_1$ halts translation while surviving $P_{\text{copy}}$ continues replicating $!D_1$.

**Conjectured open-channel $\delta$ ceiling under `commute_con0_con1 = false` (argument sketch, not yet formally proved or exhaustively searched above 3 cells):** Closed 1-cell $R_\delta = \delta(x,x)$ radicals *do* amplify from the bath via $\mathrm{Amp}_\delta + R_\delta + \delta_{\text{bath}} \to 2\,R_\delta$ (`test_lafont_genetic_code_and_perturbation_repair`). However, duplicating an *open* 3-port $\delta$ whose auxiliary channels are held apart by a binary constructor $\sigma \in \{\gamma_0, \gamma_1\}$ appears to require a distinct binary fan $\kappa \notin \{\delta, \sigma\}$ that commutes with both $\delta$ and $\sigma$. With only two constructors $\{\gamma_0, \gamma_1\}$ and $\gamma_0 \bowtie \gamma_1$ forbidden, no such $\kappa$ exists, suggesting that total open-channel $\delta$ enzymes cannot strictly increase without either $\gamma_0 \bowtie \gamma_1$ commutation or a third constructor $\gamma_2$. (Turning this sketch into an exhaustive 5-cell RAF check and a formal invariant is a Wave 2 target.)

---

### 2.2 Full Lafont commutation (`commute_con0_con1 = true`): The $(8m + 5)$-cell replicator family $R_m$ and the $m = 5$ survival phase transition

Enabling $\gamma_0 \bowtie \gamma_1$ commutation allows a $\gamma_1$-fan tree to copy the $\gamma_1$-free $\delta$-module $Q = \gamma_0(\delta(x,y), \gamma_0(x,y))$ (`[2, 0, 1, 0]`) while $Q$'s $\delta$ copies a $\delta$-free program $P_m$. Generalizing the 29-cell two-species construction (`m = 3`) in `Package::replicator_m(m)` yields, for every integer $m \ge 2$, a canonical reduced package $R_m$ with cell vector
$$\mathrm{cells}(R_m) \;=\; (5m + 6,\; 3m - 3,\; 1,\; 1) \qquad (\text{total } 8m + 5 \text{ cells, strictly } 1\text{ }\delta\text{-cell}),$$
whose four ordered collision channels with the 1-cell eraser $E = (0, 0, 0, 1)$ close $\{R_m, E\}$ exactly:

| Ordered pair | Products | Molecule change $(\Delta r, \Delta e)$ | Net bath update $\Delta \vec{B}$ |
| :--- | :--- | :---: | :---: |
| $R_m + R_m$ | $m\,R_m + E$ | $(+(m - 2),\; +1)$ | $-(m - 2)\,\mathrm{cells}(R_m) - (0,0,0,1)$ |
| $R_m + E$ | $E$ | $(-1,\; 0)$ | $+\mathrm{cells}(R_m)$ |
| $E + R_m$ | $E$ | $(-1,\; 0)$ | $+\mathrm{cells}(R_m)$ |
| $E + E$ | $E$ | $(0,\; -1)$ | $+(0, 0, 0, 1)$ |

#### Theorem 4 (Mean-Field Mass-Action Bifurcation & Universal Finite-Bath Equilibrium)
In a well-mixed finite-bath reactor containing $r$ copies of $R_m$ and $e$ copies of $E$, where $R_m + R_m$ commits with probability $p_{\text{bath}}(r, e) \in [0, 1]$ (determined by monomer availability in $\vec{B}$) while the catabolic channels $R_m + E$, $E + R_m$, and $E + E$ refund monomers (`ERAS`/`VOID`) and commit whenever $B_\epsilon \ge \text{peak}_\epsilon$:
$$\dot{r} \;\propto\; (m - 2)\,p_{\text{bath}}\,r(r - 1) - 2 r e, \qquad \dot{e} \;\propto\; p_{\text{bath}}\,r(r - 1) - e(e - 1).$$
1. **Extinction for $m \le 4$:** On the $\dot{e} = 0$ nullcline ($e \approx \sqrt{p_{\text{bath}}}\,r \le r$), even at $p_{\text{bath}} = 1$ ($e = r$),
   $$\dot{r}\big|_{e = r,\, p_{\text{bath}} = 1} \;\propto\; (m - 4)\,r^2 - (m - 2)\,r \;<\; 0 \qquad (m \in \{2, 3, 4\}).$$
   Every trajectory for $m \in \{2, 3\}$ spirals clockwise into the absorbing state $(r = 0, e = 1)$, and $m = 4$ ($m - 4 = 0$) drifts to extinction via the finite-size $-2r$ term.
2. **Homeostatic phase transition at $m \ge 5$:** For $m \ge 5$, setting $\dot{r} = 0$ and $\dot{e} = 0$ in the continuum limit yields a **unique interior fixed point** throttled purely by finite-bath starvation (`BathExhausted` on $R_m + R_m$), with **bath-independent** population ratio and commit probability:
   $$\boxed{\;\frac{e^*}{r^*} \;=\; \frac{2}{m - 2}, \qquad p_{\text{bath}}^* \;=\; \frac{4}{(m - 2)^2} \qquad (m \ge 5).\;}$$

#### Single-Seed Trajectory Check ($10^5$ and $2 \times 10^6$ Collisions) & Thermodynamic Caveat
Running `./target/release/alchemy phase 2000000` (single deterministic seed `0x5EED_0000 + m` per $m$; also checked at $10^5$ collisions) from initial population $(r_0 = 40, e_0 = 10)$ in a fixed finite bath $\vec{B}_0 = [3600, 1500, 160, 400]$ matches the mean-field ODE fixed point of the 4-reaction network:

| Daughter count $m$ | Package size | $\Delta r$ per $R_m R_m$ | Mean-field $e^* / r^*$ | Collisions survived (1 seed) | Final $(r, e)$ at $2 \times 10^6$ | Observed $e / r$ at $2 \times 10^6$ ($10^5$) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $m = 2$ | $21$ cells | $0$ | extinct | $97$ | $(0,\; 1)$ | — |
| $m = 3$ | $29$ cells | $+1$ | extinct | $289$ | $(0,\; 1)$ | — |
| $m = 4$ | $37$ cells | $+2$ | critical / extinct | $2{,}350$ | $(0,\; 1)$ | — |
| **$m = 5$** | **$45$ cells** | **$+3$** | **$2/3 \approx 0.667$** | **$2{,}000{,}000+$** | **$(138,\; 88)$** | **$0.638$** ($0.667$) |
| **$m = 6$** | **$53$ cells** | **$+4$** | **$1/2 = 0.500$** | **$2{,}000{,}000+$** | **$(109,\; 54)$** | **$0.495$** ($0.477$) |

**Crucial thermodynamic caveat (mass conservation $\ne$ detailed balance):** Although all four cell counts $\vec{M}$ are strictly conserved in a closed box, every rewrite rule above is **irreversible** ($k_- = 0$). In real physical chemistry, a closed box with reversible microscopic transitions must obey Wegscheider's condition / detailed balance and relax to a zero-flux Gibbs equilibrium — persistent cyclic turnover ($R_m + R_m \to m\,R_m + E$ balanced by $R_m + E \to E$) in a closed box without chemical-potential driving ($\Delta \mu > 0$) is a perpetual-motion cycle of the second kind! What the finite bath supplies here is a **carrying-capacity ceiling** (`BathExhausted(δ)` throttling $R_m + R_m$ down to $p_{\text{bath}} \approx 4/(m-2)^2$), confirming the irreversible kinetic ODEs rather than non-equilibrium thermodynamics.

---

## 3. Summary of Typing Disciplines for Reacting Proof-Nets / Packages

Cross-checking the untyped polarized reactor above against typed linear-logic collision guards (see GPT-6.2 Astra's derivation in `reviews/01-astra-conserved-flask-audit.md` §3) outlines four regimes:

1. **Monomorphic $\mathrm{MELL}$ (fixed root formulas):** $O(1)$ interned type-ID collision check ($A \multimap B$ meets $A$), **no closed self-maintaining cycle** under consumptive 1-port `APP` + `CLEAVE` because total unfolded root-formula size $\sum_M |\tau(M)|$ decreases strictly by $1 + 2|A| \ge 3$ on every `APP` and by $1$ on every `CLEAVE`.
2. **Rank-1 Polymorphic $\mathrm{MELL}$ (paper construction by GPT-6.2 Astra; not yet implemented or executed):** $O(n)$ shared-DAG first-order unification with occurs check (Paterson–Wegman 1978) supports a candidate 5-species cycle without recursive types — $\{H, K, I, !H, !K\}$ where $H : \forall a.\, !a \multimap (a \otimes a \otimes !a \otimes !a)$ copies and derelicts closed promoted boxes $!H, !K$ ($H\,!X \to 2X + 2\,!X$), balanced by $K : \forall a b.\, !a \multimap (b \multimap b)$ and $I : \forall b.\, b \multimap b$. Building the boxed $\mathrm{MELL}$ net evaluator to run this cycle in code is an open Wave 2 task.
3. **Stratified Elementary / Light Linear Logic ($\mathrm{EAL}$ / $\mathrm{LLL}$):** Preserving box depth across collisions forbids dereliction $!a \multimap a$, so total depth-0 surface arrows strictly decrease on every consumptive `APP` unless the flask boundary explicitly unboxes closed promoted values between collisions.
4. **Polarized 4-Symbol Interaction Combinators (`CON_0`, `CON_1`, `DUP`, `ERA`):** $O(1)$ local port dispatch with zero unification overhead, exact 4-species mass conservation, substrate-specific $\gamma_1$-guarded genetic closure ($S \circ S = S$) under `commute_con0_con1 = false`, and million-collision finite-bath homeostasis ($R_m, m \ge 5$) under `commute_con0_con1 = true`.
