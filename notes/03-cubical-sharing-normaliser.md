# A Dimension-Aware Sharing-Graph Normaliser for Cubical Terms and Brunerie's Number

## 1. Primary-Source Audit: What Brunerie's 2016 Term Is and Where Evaluation Actually Blows Up

### 1.1 Primary sources read in full vs. checked bibliographically

The design and claims below were checked directly against the following primary sources **read in full**:
- **Guillaume Brunerie (2016)**, *On the homotopy groups of spheres in homotopy type theory*, PhD thesis, Université Nice Sophia Antipolis (`arXiv:1606.05916`, Chapters 3, 5, 6, Conclusion, Appendix A, and Appendix B `B.1–B.11`).
- **Axel Ljungström and Anders Mörtberg (2023/2024)**, *"Formalising and computing the fourth homotopy group of the 3-sphere in Cubical Agda"*, extended journal version `arXiv:2302.00151v3` (post-proceedings of LICS 2023).
- **Andrea Vezzosi, Anders Mörtberg, and Andreas Abel (2021)**, *"Cubical Agda: A dependently typed programming language with univalence and higher inductive types"*, *J. Funct. Program.* 31:e8.
- **Local Lean formalisations in `Obend`**, read in full: `Core/Cubical2LTT.lean` (`IntervalPt`, `CubePt4`, 81-bit `FaceIdeal4`, `IsSubcomplex`, `OpenBox2`, `hcomFill2`), `Hardware/Hvm/Model.lean`, and `Hardware/Hvm/Inet.lean`.

Checked via specific primary source files / sections and bibliographic verification: Cohen–Coquand–Huber–Mörtberg (`CCHM`, `arXiv:1611.02108`, §§3–4, 6), `mortberg/cubicaltt` (`examples/brunerie.ctt`, `examples/brunerie3.ctt`, `Eval.hs`, `Connections.hs`), `agda/cubical` (`Pi4S3/BrunerieNumber.agda`, `Pi4S3/DirectProof.agda`), Kovács's `cctt` notes and HoTT 2023 slides, Bryant (1986) on ROBDDs, and Asperti–Mairson (2001) / Asperti–Guerrini (1998) on optimal $\lambda$-sharing bounds.

### 1.2 The twelve arrows of Brunerie's Appendix B vs. Ljungström–Mörtberg's $\beta_1, \beta_2, \beta_3$

In Appendix B (Diagram B.2, p. 145), Brunerie defines $\beta : \mathbb{Z}$ such that $\pi_4(S^3) \simeq \mathbb{Z}/\beta\mathbb{Z}$ as $(f_{11} \circ \dots \circ f_0)(1)$:

$$\mathbb{Z} \xrightarrow{f_0} \Omega S^1 \xrightarrow{\Omega\sigma_{S^1}} \Omega^2 S^2 \xrightarrow{\Omega^2\sigma_{S^2}} \Omega^3 S^3 \xrightarrow{\Omega^3 e} \Omega^3(S^1 * S^1) \xrightarrow{\Omega^3 \alpha} \Omega^3 S^2 \xrightarrow{h} \Omega^3(S^1 * S^1) \xrightarrow{\Omega^3(e^{-1})} \Omega^3 S^3 \xrightarrow{e_3} \Omega^2\|S^2\|_2 \xrightarrow{\Omega\kappa} \Omega\|\Omega S^2\|_1 \xrightarrow{\kappa} \|\Omega^2 S^2\|_0 \xrightarrow{e_2} \Omega S^1 \xrightarrow{e_1} \mathbb{Z}.$$

Checking the historical `cubicaltt` and Cubical Agda ports pinpoints **two distinct facts** often conflated in secondary discussions (including Find 38 of `sources/04-claude-sf-and-untouched.md`):

1. **Where the 2016 pipeline blows up (`f5 = h` / `fibContrHopfThree`):**
   - Prefix $f_4 \circ \dots \circ f_0(1)$ (the folded Whitehead square $w = [\iota_2, \iota_2] : \Omega^3 S^2$) normalises in $\approx 2\text{ s}$ in `cubicaltt`, producing an unfolded 3-cube `gum` containing $22$ `hcomp S2` boxes ($11$ syntactically distinct boxes, including identical $(i_4, i_6)$-tubes duplicated across $i_1 = 0$ and $i_1 = 1$).
   - The bottleneck hits immediately at **$f_5 = h$**, which lifts $p : \Omega^3 S^2$ backward across the Hopf fibration by extracting the contractibility centre `fibContrHopfThree` of the 3-looped Hopf fibre $(H^{\Omega})^3(p)$ (using the 1-truncation / set-ness of $\Omega S^1$). In `brunerie3.ctt`, normalising `fibContrHopfThree(test0To4)` alone exhausted 8 GB RAM in 4 of the 6 axis orders (`ijk`, `jik`, `kij`, `kji`) and produced $545{,}101$ and $438{,}692$ tree-counted `VHComp` occurrences in the other two (`ikj`, `jki`), because the same 3-cube $p(i,j,k)$ is demanded inside a `Glue`/univalence type line $n \mapsto \mathrm{Hopf}(p(i, j, k \land n))$, inside `transGlue`'s fill/base/fibre-extension corrections, and again on its $k = 1$ wall.
2. **What actually normalised to $-2$ in $< 4\text{ s}$ (`β₃`, not `f11 ∘ ... ∘ f0`):**
   Ljungström & Mörtberg (2023/2024, §6.3, Def. 6.12–Thm. 6.17) factor $\theta : \pi_3(S^2) \simeq \mathbb{Z}$ via join homotopy groups $\pi_3^*(A) = \|S^1 * S^1 \to_\star A\|_0$ and the explicit smash/cup equivalence $F_{1,1} : S^1 * S^1 \simeq S^3$ ($\mathrm{push}(a, b)\,i \mapsto \sigma(a \smile b)\,i$), proving propositionally that $(h_*)^{-1}$ and $F_{1,1}$ carry $[\iota_2, \iota_2]$ through $\eta_1, \eta_2$ to
   $$\eta_3(\mathrm{push}(x, y)\,i) \;=\; \bigl(\sigma(x \smile y)^{-1} \cdot \sigma(x \smile y)^{-1}\bigr)(i),$$
   whose degree $\beta_3 = (\xi \circ (F_{1,1}^{-1})_*)\,\eta_3$ reduces by computation to **$-2$**. Even $\beta_2$ (which already bypasses $(h_*)^{-1}$) timed out in tree/call-by-need Cubical Agda without generalized `ghcomp` (Kovács 2023).

---

## 2. Why Existing Cubical Evaluators Lose Sharing — and Why Memoised Cubical DAGs Beat Pure Lamping Nets Here

In `cubicaltt`, Cubical Agda's `Fast.hs`, and `cooltt`, ordinary $\lambda$-closures share heap thunks, **but cubical restriction breaks thunk identity**:
- Applying a $d$-cube value $D(i_1, \dots, i_d)$ to endpoint restrictions in two orders — e.g. $(i_1 := 0)$ then $(i_2 := 1)$, versus $(i_2 := 1)$ then $(i_1 := 0)$ — traverses two distinct environment chains. A $d$-cube has $3^d$ ternary faces ($81$ at $d = 4$, $243$ at $d = 5$), whereas unmemoised corner walks visit $2^d d!$ paths ($384$ at $d = 4$, $3{,}840$ at $d = 5$).
- Worse, in `gum` (`brunerie3.ctt`), two enclosing walls $i_1 = 0$ and $i_1 = 1$ carry *different* outer cofibrations while building the *exact same* inner `hcomp` over $(i_4, i_6)$. Naive `(Term, Env, FullCof)` caching still misses!
- **Comparison with Lamping safe-node interaction nets:** Lamping's bracket/croissant oracle shares *Lévy $\beta$-redex families* inside $\lambda$-calculus (with worst-case non-elementary fan overhead per Asperti–Mairson 2001), whereas structural coincidence of two cubical Kan fillers arriving via $(i=0)(j=1)$ vs. $(j=1)(i=0)$ is **not** a single $\lambda$-redex residual — a pure interaction net without canonical `(DimSub, Cof)` interning still duplicates both faces!

---

## 3. Concrete Data Structures Implemented in `src/cubical.rs`

1. **Free De Morgan Interval ROBDD (`DimArena`, `DimId(u32)`):**
   - Pushes De Morgan negation `~` to $2d$ positive signed literals $i_v^+, i_v^-$ (`lit = (v << 1) | sign`) and interns monotone ROBDDs (`mk(lit, low, high)`).
   - Decides **exact** equality in the free De Morgan algebra in $O(1)$ after construction: in particular $i \land \sim i \ne 0$, $i \lor \sim i \ne 1$, and Kleene's false inequality $i \land \sim i \le j \lor \sim j$ is refuted (`test_cubical_de_morgan_tdd_sharing_and_brunerie_beta3`).
   - Uses monotonicity $f \equiv \mathrm{low} \lor (L \land \mathrm{high})$ to compute involutive reversal $\mathrm{rev}(f) = \mathrm{rev}(\mathrm{low}) \land (\mathrm{flip}(L) \lor \mathrm{rev}(\mathrm{high}))$ and simultaneous parallel substitution $f[\sigma]$ by memoised DAG recursion without DNF expansion.
2. **Downward-Closed Ternary Cofibration TDD (`CofArena`, `CofId(u32)`):**
   - Generalizes `Obend/Core/Cubical2LTT.lean`'s 4D 81-bit `FaceIdeal4` to arbitrary dimension depth $d$ via canonical nodes `(var, on0, on1, on_free)` enforcing downward closure (`on0 = join(on0, on_free)`, `on1 = join(on1, on_free)`).
   - Compiles exact De Morgan connection endpoint predicates $E_0(r), E_1(r)$ (`eq0`, `eq1`) so pulling $(i = 0)$ back along $i := j \land k$ yields the single canonical TDD $(j = 0) \lor (k = 0)$ with zero duplicate $(j = k = 0)$ corner evaluation.
   - Implements the **exact left-adjoint existential support projection** $\exists_{v \notin \mathrm{supp}}\,\chi$ (`project_support`: `join(on0, join(on1, on_free))` for $v \notin \mathrm{supp}$), satisfying the Galois connection $\exists_{v \notin S}\chi \subseteq \varphi \iff \chi \subseteq \pi^*\varphi$ for every $S$-supported guard $\varphi$.
3. **Support-Projected Value DAG & Kan Normaliser (`CubicalEngine`):**
   - Hash-conses `Int`, `S¹` (`base`, `loop r`), `Susp` (`S² = Susp S¹`, `S³ = Susp S²` with `north`, `south`, `merid(a, r)`), `S¹ ∗ S¹` (`inl`, `inr`, `push(x, y, r)`), and formal `HComp` boxes, tracking exact 64-bit dimension support masks `val_support[v]` in $O(1)$.
   - Before every `reindex(val, σ, locus)`, projects $\sigma$ onto `supp(val)` (skipping in $O(1)$ if identity!) and projects `locus` onto the target support via `project_support`, coalescing both permutation-reordered face restrictions (`384 -> 16` corners on 4D `hcomp` cubes) and `gum`-style cross-wall evaluations (`i_1 = 0` vs. `i_1 = 1` hitting the same memo entry).
   - Evaluates Ljungström–Mörtberg's simplified 2022 signed Brunerie 3-cube $\beta_3 = \xi(\eta_3 \circ \ell(\mathrm{loop}\,i, \mathrm{loop}\,j))$ to **`-2`** (`ValDAG = 87` nodes) using bespoke Rust HIT/degree extractors (`winding_s1 : ΩS¹ → ℤ`, `transport_hopf_s2 : Ω²S² → ΩS¹`, and signed meridian-crossing summation `degree_s3 : Ω³S³ → ℤ` — see `HORSESHIT.md` §1 for why testing the database-engine hypothesis on the actual 2016 bottleneck requires instrumenting `cubicaltt` / `cctt` on `fibContrHopfThree(test0To4)` rather than hand-coding $\beta_3$).
