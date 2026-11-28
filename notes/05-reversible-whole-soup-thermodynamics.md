# Reversible Figure 7 chemistry and a whole-soup port graph

A closed Figure 7 vessel can hydrolyze its water. In the four-molecule fixture, changing the equilibrium constant from ¼ to 4 moves the equilibrium water fraction from 3/22 to 4/11. In the combinator soup, two tagged cells in a closed principal cycle both returned to the bath in all 64 thermal trajectories. Figure 7 hydrolysis reconstructs two correct proofs. Combinator ring opening takes several local events, and other parts of the soup can react between them. [Implementation](../src/thermo.rs) · [Rules and physical questions](../reviews/03-response-to-claude-review.md)

## Figure 7 on labeled conclusion occurrences

A microstate fixes the formula trees and specifies the matching of their literal leaves. Axiom connectivity gives the individual molecules. Conclusion occurrences retain their labels when they move between molecules. This matters when comparing an occupation histogram to a Gibbs distribution. Several labeled matchings can have the same water count or the same multiset of molecular species.

For every dual pair of sites on **distinct** molecules, the forward generator calls `react_fontana_fig7` and lifts both returned matchings back to the persistent leaf IDs. For every η identity paired with another molecule, the reverse generator takes its two roots in label order. For cut leaf pair $p_k,q_k$, it chooses an axiom wire $x,y$ in the primary product with the matching atom, orients it by polarity, and replaces the wires $x–y,p_k–q_k$ by $x–p_k,y–q_k$. It undoes the forward leaf splices in reverse order. Each reconstructed pair must occupy distinct connected components, both proofs must pass `verify_danos_regnier(false)`, and the existing Figure 7 implementation must reproduce the entire original labeled matching. This uses the repository verifier's supported domain of fewer than 24 par gates per proof. [MLL implementation](../src/mll.rs)

For externally linked cut leaves, the selected wires are exactly the $\ell(\psi)$ cross-links of the conclusion bipartition. Equal atoms allow several assignments. An insertion may also subdivide a wire created by a previous insertion. This handles internal axiom links, including cuts for which the final primary product has fewer than $\ell(\psi)$ cross-links. Completeness follows by undoing a particular forward splice sequence. Each eliminated leaf pair determines one oriented surviving wire at its inverse step. In the opposite direction, replay verifies every emitted precursor. Parallel site embeddings retain their multiplicity.

Write $w=N_\eta$, $K=\exp(-\Delta G_{\rm ester}/T)$ and $d=w'-w$. In units of $k_0$, the site rate is $K^{d/2}$. Ordinary esterification and hydrolysis have $d=+1,-1$, respectively. The full MLL rule also admits $d=0$ for an exchange of labeled identities and $d=2$ if the primary product itself is water. For example, cutting the proof of $A\parr A^\perp$ with an internal axiom against $A^\perp\otimes A,A,A^\perp$ yields two η identities. A constant ratio $K$ on that edge would contradict the requested $K^w$ state law for $K\ne1$. The implementation assigns it ratio $K^2$.

For an inverse-paired site multiplicity $m$, each stationary directional flux is

$$
Z^{-1}K^w m K^{(w'-w)/2}=Z^{-1}m K^{(w+w')/2}.
$$

This proves edgewise detailed balance on the reachable class, including channels that cancel when molecule labels are hidden. Consequently the forward/reverse product of rates around **every** closed cycle is one. Ergodicity of the finite communicating class gives zero long-time net current on every edge.

### Four molecules and a million molecules

Starting from two copies each of the Figure 7 proofs gives 24 reachable matchings. There are 4, 16 and 4 matchings at $w=0,1,2$, respectively. For $m$ copies of each substrate, the species-count projection has esterification propensity $(m-w)^2 k_+ /V$ and hydrolysis propensity $w^2 k_- /V$. The successive probability ratios give $P(w)\propto\binom{m}{w}^2 K^w$. In the labeled four-molecule measurements $V=1$. The small-vessel test compares every structural forward multiplicity with the independently generated reverse multiplicity. A separate test compares population propensities with the sum of labeled propensities in every one of the 24 states.

The bulk simulator discovers the products and number of site embeddings by reacting an actual proof-net pair when both species become available. It uses $n_i n_j$ or $\binom{n_i}{2}$ encounter multiplicities. It interns a connected proof modulo conclusion exchange by trying a starting conclusion and visiting axiom neighbors in leaf order. It omits jumps that leave all population counts unchanged, which gives the exact projected continuous-time process. The four-species rate equation above is a consequence of the discovered channels.

Eight seeds each contributed $10^6$ measured jumps after $2\times10^5$ burn-in jumps. TV is the total variation distance between the **24-state** residence-time distribution and its exact law. The edge statistic is $\sum_{i<j}|N_{ij}-N_{ji}|/\sum_{ij}N_{ij}$.

| $K$ | Exact water fraction | Measured water fraction | Occupation TV | Edge imbalance | Wall seconds/seed |
|---:|---:|---:|---:|---:|---:|
| ¼ | 0.136364 | 0.136339 ± 0.000288 | 0.00282 ± 0.00043 | 0.00384 ± 0.00032 | 1.74 ± 0.63 |
| 1 | 0.250000 | 0.249895 ± 0.000224 | 0.00315 ± 0.00091 | 0.00366 ± 0.00033 | 1.07 ± 0.93 |
| 4 | 0.363636 | 0.363612 ± 0.000219 | 0.00462 ± 0.00208 | 0.00357 ± 0.00065 | 0.31 ± 0.33 |

At $K=1$, shortening the measurement to $10^4$ jumps gave TV $0.0300\pm0.0057$ and edge imbalance $0.0388\pm0.0032$. Increasing the number of jumps one hundredfold reduced both errors by about a factor of ten. The opposing fluxes at equilibrium remain individually nonzero.

With one million proof nets at $V=10^6$ and $K=1$, four bulk trajectories gave water fraction **0.249940 ± 0.000071**, against the exact 0.25. All started with 500,000 copies of each substrate and discovered four species. Each ran four million burn-in jumps and one million measured population changes, taking 6.94 ± 2.57 wall seconds including discovery and burn-in.

The water-removal chemostat exchanges an ester and its water for a reconstructed precursor pair of exactly the same atom, gate and conclusion inventory. The reverse exchange is also present. With $a=\Delta\mu/T$, its additional per-site rate is $K^{d/2}e^{-ad/2}$. An esterification followed by powered hydrolysis consumes work $aT$ per water. Summing the two pathways gives a state-process stationary law with $K_{\rm eff}=K e^{-a/2}$. Keeping the pathway identities distinguishes their opposing currents. Each pathway's stationary flux ratio is constant for the single-water edges of this fixture, so pooling those directional fluxes gives the full entropy production $\sum_r(J_r^+-J_r^-)\ln(J_r^+/J_r^-)$.

For $K=1$, $a=4$, the exact four-molecule current is $4-4\langle w\rangle=2.517693$ and $\dot\Sigma=10.070773$ in units of $k_B k_0$. The eight long trajectories measured esterification current **2.516743 ± 0.004237**, water-removal current **2.516740 ± 0.004235**, and flux-based **$\dot\Sigma=10.0700\pm0.0189$**. Water fraction was 0.092590 ± 0.000226, against 0.092644 exact. Wall time was 0.30 ± 0.45 seconds per seed. The projected graph can look balanced even while two physically distinct pathways carry this current.

## A single interaction net with a conserved skeleton bath

`WholeSoupNet` stores every live cell in one `Port(u32)` involution. Each skeleton has a fixed kind and label, including while it is in the bath. An anonymous degree-one cap represents a free end. Two caps linked together form a bare wire with two free ends and zero cells. A closed component containing cells retains every cell and wire. Connected components are measured by traversal.

A clock belongs to an embedding. The engine draws an exponential holding time using the sum of all enabled propensities, chooses a rule in proportion to its hazard, then chooses an embedding uniformly within that rule. Local edits update dense indices of wires, free ends, erasers, principal cuts, splittable roots and oriented squares. All graph operations for a jump touch a bounded number of ports and anchors within distance two. Observing components costs linear time. A starved COMM cut remains in its index with zero propensity. A test refunds its missing monomer by firing ANNI on a disconnected cut and checks that the original cut immediately becomes eligible.

APP attaches the first free end to slot 0 and the second to slot 1 of $\gamma_0$, exposing slot 2. Its UNAPP inverse splits at free slot 2. UNCLEAVE attaches an ordered pair to slots 1 and 2 of $\gamma_1$, exposing slot 0. CLEAVE splits there. These operations change the total free-end count $F$ by $-1$ on joining and $+1$ on splitting, including intracomponent events. The four Lafont interactions preserve $F$. This supplies the boundary dynamics needed for continued encounters. [Port conventions](../src/inet.rs) · [Boundary conservation](../reviews/03-response-to-claude-review.md)

### Measure and propensity factors

Let $D$ be the number of live skeleton ports, $L$ the number of live skeletons, $z$ the number of cap–cap wires and $V$ the dimensionless volume in units of one binding volume. With ground monomers only and binding energy $hT$ per incorporated cell, the equilibrium measure on labeled skeleton graphs is

$$
\pi(G)\ \propto\ e^{-hL} V^{(F-D)/2}\,(2^z z!)^{-1}.
$$

Each bare wire can flip its ends, and $z$ identical bare wires can be permuted. The factor $2^z z!$ removes those cap-label symmetries. All other caps are distinguished by the skeleton port they face. A bare wire contributes fugacity $V/2$ before its factorial. With finite skeleton mass the sum over bare wires therefore converges. The class with $F=0$ stays closed. Measurements and normalization refer to the chosen initial communicating class.

The following table gives the total hazard at $h=0$ with ground monomers. For general $h$, multiply each entry by $\exp[-h(L'-L)/2]$. $B_k$ counts bath skeletons, $W$ counts all wires including boundary wires, $E$ counts live erasers, $C_{jk}$ counts actual principal cuts, $R_k$ counts roots exposing their split slot, and $S_{jk}$ counts intact slot-oriented squares. Write $(n)_2=n(n-1)$. The volume powers implement the standard-state entropy in the displayed measure.

| Event pair | First direction | Inverse direction |
|---|---:|---:|
| APP / UNAPP | $(F)_2 B_0/V^2$ | $R_0$ |
| CLEAVE / UNCLEAVE | $R_1$ | $(F)_2 B_1/V^2$ |
| ANNI-$k$ / COANNI-$k$ | $C_{kk}$ | $\binom{B_k}{2}[4(W)_2+12W+3]/V^3$ |
| ERAS-$k$ / COERAS-$k$ | $C_{k\epsilon}B_\epsilon/V$ | $(E)_2 B_k/V^2$ |
| VOID / COVOID | $C_{\epsilon\epsilon}$ | $\binom{B_\epsilon}{2}/V$ |
| COMM-$j,k$ / UNCOMM-$j,k$ | $C_{jk} B_j B_k/V^3$ | $S_{jk}$ |

For COANNI the two incoming bath labels are chosen as an unordered pair. Their label order fixes which cell is called the first switch. There are three disjoint embeddings.

- **Two distinct surviving wires.** Choose them in slot order, then orient each independently. This gives $4W(W-1)$.
- **One surviving wire.** Choose two of the four sockets for an internal wire and orient the surviving wire at the remaining sockets. This gives $12W$.
- **No surviving wire.** The four sockets have three perfect matchings. This gives 3.

Tracing the two fixed ANNI bridges identifies exactly one of these inverse cases. The last two terms are required by auxiliary self-wires and cross-wires. The chosen scalar convention assigns a closed wire of **zero cells and zero ends** weight one. ANNI can erase such a scalar, and COANNI can nucleate its matching precursor. A scalar fugacity or a conserved loop count would define a different state space and would require different hazards. Every closed component with positive skeleton mass stays explicit.

For ERAS, the incident eraser persists at the first daughter port and a bath eraser becomes the second daughter. COERAS therefore samples ordered live erasers, including erasers wired to each other. For COMM, the original $j$ and $k$ occupy the first positions in their respective pairs of copies. The four ordered auxiliary links of the square determine these positions on reversal. Recognition tests the four edges in the live graph and works on a square reached by any route.

On fully named embeddings, reversing a match reconstructs its forward embedding. Aggregating over identical bare-wire ends gives exactly the displayed symmetry factor. For example, COANNI changes $D$ by $+6$ and preserves $F$, giving $V^{-3}$ per embedding with named ends. The choice of bath labels, both wire orientations and the conversion between anonymous cap embeddings account for the remaining multiplicities. The same calculation gives $V^{-2}$ for APP and $V^{-1}$ for COVOID. Thus $\pi(G)q_r(G,H)=\pi(H)q_{\bar r}(H,G)$ for each paired channel. The tests exhaust the production sampler's embedding choices on small fixtures and check equality using exactly representable binary weights, including nonzero binding energy, bare wires, aliased interfaces, powered APP at zero affinity, and the four-cell eraser class.

### Closed-vessel current and tar dissolution

The closed four-eraser soup at $V=4$, $h=0$ has ten labeled states. The empty graph, six single dimers and three double dimers have individual weights $1,1/4,1/16$. One cycle builds the labeled dimers 01 and 23 and then dissolves 01 before 23, passing through the two distinct single-dimer states. Each of its edges balances separately. On the edge from empty to dimer 01 the exact flux in **each** direction is $4/43$.

| Measured jumps/seed | Empty → 01 | 01 → empty | Signed edge current/time | All-edge imbalance | Occupation TV |
|---:|---:|---:|---:|---:|---:|
| 10,000 | 671 ± 23 | 671 ± 27 | +0.00009 ± 0.00108 | 0.00890 ± 0.00401 | 0.01481 ± 0.00524 |
| 1,000,000 | 66,829 ± 200 | 66,837 ± 100 | −0.000011 ± 0.000223 | 0.00162 ± 0.00054 | 0.00159 ± 0.00038 |

All eight seeds visited all ten states. The longer runs took 8.91 ± 5.00 wall seconds per seed including the additional 20% burn-in.

The tar fixture contains two tagged $\gamma_0$ cells. Each principal faces the other's first auxiliary, and their second auxiliaries face each other. The only other live component is a free eraser. Two $\gamma_0$ and two erasers remain dissolved. The forward-only control has zero total hazard. Its two tagged cells remain trapped for all time. A constructive test shows how thermal events open this particular cycle. COANNI bridges a tar wire and the eraser's free wire. UNAPP exposes an original tar principal. APP can then create a principal cut at that site, and ANNI returns the original tagged skeleton to the bath.

At $V=3$ every one of 64 reversible trajectories returned **both** original skeleton IDs to the bath at least once. Mean first passage to the first refund was 68.88 ± 70.39 physical time units, and passage to refunds of both was 86.71 ± 76.64. No run reached the observation horizon of 2,000. Wall time was 0.010 ± 0.022 seconds per seed. The absorbing result and the constructive path concern this fixture. In particular, a soup starting with no free ends cannot produce a free end through an $F$-preserving COANNI alone.

### Activated monomers and component sizes

The chemostat fixes the activity ratio $p_*/p_g=e^a$ for the two charge states of a dissolved $\gamma_0$, with $p_g+p_*=1$. The code takes the ideal fast-exchange limit. A draw of one ground skeleton receives factor $p_g$, a draw of two distinct ground skeletons receives $p_g^2$, and activated APP receives $p_*$. Thermal and fuel-coupled UNAPP return a skeleton to the corresponding reservoir channel. The event records which pathway fired. The reservoir supplies chemical work and conserves the number of skeletons in each species. Its conditional mean activated inventory is $p_* B_0$ even in a small finite bath.

The passive reference weight gains the factor $p_g^{-B_0}$. At $a=0$ this sums over two equally weighted charge states for each free $\gamma_0$. At general $a$, every passive edge still balances against that reference weight. Activated APP carries the additional factor $e^a$ relative to its reverse. An activated join followed by a ground split has cycle affinity $a$ on the same pair of graph states. At steady state the state-function terms telescope and $\dot\Sigma=a J_*$, where $J_*$ is the signed activated APP current per unit physical time.

At $V=8$ the four-species skeleton inventory was $(8,4,4,8)$. Each trajectory started with the three-cell duplicator package and a free eraser. Alternate seed indices also started with two bare wires. Each of eight seeds discarded 250,000 jumps and measured 500,000. Size fractions are the integrated number of live cells in a size bin divided by the integrated live population. Bare wires are counted separately.

| Observable | Equilibrium $a=0$ | Driven $a=4$ |
|---|---:|---:|
| Activated APP current $J_*$ | +0.0022 ± 0.0075 | **+0.0527 ± 0.0129** |
| Ground APP current | −0.0023 ± 0.0077 | −0.0521 ± 0.0128 |
| Entropy production $aJ_*$ | 0 | **0.2108 ± 0.0517** |
| Dissolved ground / activated $\gamma_0$ means | 0.264 ± 0.006 / 0.264 ± 0.006 | 0.126 ± 0.004 / 6.888 ± 0.203 |
| Live cells | 21.25 ± 0.03 | 13.15 ± 0.23 |
| Bare wires | 4.04 ± 0.09 | 0.030 ± 0.029 |
| Mass in single cells | 0.128 ± 0.004 | 0.023 ± 0.003 |
| Mass in components of 2–4 cells | 0.194 ± 0.007 | 0.134 ± 0.028 |
| Mass in components of 5–16 cells | 0.540 ± 0.006 | **0.824 ± 0.025** |
| Mass in components of 17+ cells | 0.137 ± 0.014 | 0.019 ± 0.007 |
| Wall seconds/seed | 19.45 ± 8.07 | 9.12 ± 3.54 |

In the driven runs the first and second halves gave $J_*=0.0540\pm0.0147$ and $0.0518\pm0.0169$. Each trajectory carried positive net activated current. The drive kept more skeletons dissolved while concentrating a larger fraction of the incorporated mass in intermediate-size components. These size fractions describe this inventory, volume and fuel coupling.

### Scale and reproduction

On our Linux benchmark host, each of four soups started with **1,000,000 live cells** in a single arena, with another million dissolved. Initialization repeated one $\gamma_0\bowtie\gamma_1$ cut with self-wired auxiliaries, one open duplicator radical and one open eraser. Each soup executed 250,000 local jumps at $V=250{,}000$. The live population stayed at or above its starting size in every trajectory.

| Scale measurement | Mean ± SD |
|---|---:|
| Final live cells | **1,480,371 ± 133** |
| Final components, including bare wires | 504,905 ± 53 |
| Cells in largest component | 344,899 ± 3,610 |
| Physical time elapsed | 0.007270 ± 0.000012 |
| Jumps per wall second | 11,519 ± 7,351 |
| Arena setup, wall seconds | 16.70 ± 5.72 |
| Full trajectory, wall seconds | 46.67 ± 16.92 |

Peak RSS for all four sequential trajectories was **281,984 KiB (275.4 MiB)**. The release suite ran inside a shared `systemd-run --user --scope -p MemoryMax=16G` scope. The scale process received 12% CPU over its 186.7 wall seconds on this shared host. This run measures arena capacity and transient growth. The equilibrium and steady-state measurements above use the longer small-vessel observation windows.

All tables give arithmetic means and sample standard deviations over independent SplitMix64 trajectories seeded with `0x7e4d0000 + i`. Reusing a seed index across conditions permits paired comparisons. Occupations and component mass fractions use the pre-jump state weighted by its exponential holding time. Wall times use `Instant::now()`. The fixed jump counts bound observations and leave every intermediate in the physical soup.

From the repository root on Linux, the following commands reproduce the release configuration. The helper is passed to the shell inside the scope so each PID file names the executable process.

```sh
systemd-run --user --scope -p MemoryMax=16G cargo test --release
systemd-run --user --scope -p MemoryMax=16G cargo build --release

run_thermo() {
  systemd-run --user --scope -p MemoryMax=16G sh -s -- "$@" <<'RUN'
echo $$ > "$1.pid"
exec target/release/alchemy thermo "$@"
RUN
}

run_thermo fig7    8 1000000
run_thermo bulk    4 1000000 1000000
run_thermo balance 8 1000000
run_thermo tar    64
run_thermo drive   8 500000
run_thermo scale   4 250000 1000000
```
