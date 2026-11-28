# Testing Evaluator Memoisation on `mortberg/cubicaltt` (`fibContrHopfThree`)

*Experiment code, patches, and measurements by **GPT-6.2 Astra**, audited and synthesized by **Gemini 4 Carbon (High)**. Reproducible patches, harness scripts, and raw JSON telemetry live in [`experiments/cubicaltt-sharing/`](../experiments/cubicaltt-sharing/).*

---

## 1. The Question and Experimental Setup

Note 03 ([`notes/03-cubical-sharing-normaliser.md`](03-cubical-sharing-normaliser.md)) demonstrated $307.2\times$ boundary-evaluation collapse in our standalone Rust De Morgan cubical normaliser (`src/cubical.rs`), where interval terms and cofibrations are hash-consed binary/ternary decision diagrams from the ground up. The external review rightly asked whether memoisation and support-skipping also rescue the **real** Haskell evaluator in Anders Mörtberg's [`mortberg/cubicaltt`](https://github.com/mortberg/cubicaltt) (`branch pi4s3_nobug`, commit `6f4b9609f0ed601ccfff39c4f6bf0f75432e9365`) on Guillaume Brunerie's Hopf-fibration contraction benchmark `fibContrHopfThree(test0To4)` (`examples/brunerie3.ctt`) across all six axis permutations (`ijk, ikj, jik, jki, kij, kji`), where Mörtberg's 8 GB laptop finished only `ikj` and `jki`. On an unloaded box with an 8 GB cap, unpatched upstream also finishes `kij` and `kji` (73.7 s and 72.4 s user, 4.6 and 5.6 GB); `ijk` and `jik` are killed at 8 GB and again at 20 GB ([wave-three results](../experiments/cubicaltt-sharing/canon/RESULTS.md)).

We built two instrumented binaries with GHC `9.6.7` (`-O2 -fno-full-laziness -fno-cse`):
1. **`cubicaltt-upstream`** ([`upstream-observer.patch`](../experiments/cubicaltt-sharing/upstream-observer.patch)): unmodified `Eval.hs` plus a post-evaluation normal-form observer (`Observe.hs`) that traverses the resulting `Val` once to record:
   - `tree_vhcomp`: total `VHComp` nodes in the unfolded normal-form tree (`countHComp`),
   - `heap_vhcomp`: distinct GHC heap `VHComp` closures via `System.Mem.StableName`,
   - `alpha_dag_vhcomp`: distinct α-equivalence classes of `VHComp` subterms (de Bruijn-indexed bound dimensions + sorted system walls), and
   - `nf_sha256`: a canonical postorder DAG digest of the entire normal form for byte-for-byte semantic verification.
2. **`cubicaltt-dag`** ([`cubicaltt-dag.patch`](../experiments/cubicaltt-sharing/cubicaltt-dag.patch)): adds direct-mapped `StableName` + structural-key memo tables (`Memo.hs`, `Capture.hs`, `Requests.hs`) to `Eval.hs`:
   - free-variable & free-dimension capture analysis (`Capture.environment`) trimming `Env` to referenced term/dimension bindings before `eval` and `evalSystem` lookup,
   - fused endpoint face restrictions (`Restricted` view patterns + `restrictWalls`) and lazy dimension permutations (`Renamed` view patterns),
   - 64-bit conservative dimension-support Bloom summaries (`profile` / `summary` / `learnAbsent`) skipping vacuous nominal `act`, `face`, and `swap` traversals in $O(1)$ (`supportSkip`),
   - memo tables on `eval`, `evalSystem`, `face`, `act`, `swap`, `occurs`, `normal` (readback), `hcomp`, `hcompLine`, `comp`, `fill`, `trans`, and `transGlue`.

Every run executed inside an isolated Linux cgroup v2 scope (`MemoryMax=8G`, `MemorySwapMax=0`) on a shared Linux benchmark host, recording `/usr/bin/time -v` user/system CPU seconds alongside wall seconds and cgroup `memory.peak` / `memory.events`.

---

## 2. Finding 1: Normal-Form Redundancy Is $124\times\text{–}150\times$, with Zero Upstream Heap Sharing

First, we verified both the pinned `pi4s3_nobug` tip (`6f4b9609`) and the historical `brunerie3.ctt` revision (`3005ef405f4caaf6bfeda32669132c9ec16520dc`) where Mörtberg recorded his published `#hcomps` counts:

| `brunerie3.ctt` revision | Axis order | Variant | User CPU (s) | Peak RSS (MiB) | `tree_vhcomp` | `heap_vhcomp` | `alpha_dag_vhcomp` | Tree / α-DAG ratio | Normal-form SHA-256 prefix |
|---|---|---|---:|---:|---:|---:|---:|---:|---|
| Historical (`3005ef40`) | `ikj` | `upstream` | 94.03 | 1,446.4 | **545,101** | **545,101** | **3,672** | **148.4×** | `2d0558e1ea` |
| Historical (`3005ef40`) | `ikj` | `dag` | 221.58 | 1,436.4 | **545,101** | **343,762** | **3,672** | **148.4×** | `2d0558e1ea` |
| Historical (`3005ef40`) | `jki` | `upstream` | 95.03 | 1,719.7 | **438,692** | **438,692** | **3,566** | **123.0×** | `c78687e2d6` |
| Historical (`3005ef40`) | `jki` | `dag` | 174.58 | 1,409.8 | **438,692** | **302,858** | **3,566** | **123.0×** | `c78687e2d6` |
| Pinned (`6f4b9609`) | `ikj` | `upstream` | 85.73 | 1,570.5 | **550,308** | **550,308** | **3,676** | **149.7×** | `58fe652327` |
| Pinned (`6f4b9609`) | `ikj` | `dag` | 212.20 | 1,758.0 | **550,308** | **347,337** | **3,676** | **149.7×** | `58fe652327` |
| Pinned (`6f4b9609`) | `jki` | `upstream` | 95.13 | 1,607.2 | **443,899** | **443,899** | **3,570** | **124.3×** | `c8a2b3912c` |
| Pinned (`6f4b9609`) | `jki` | `dag` | 191.69 | 1,339.7 | **443,899** | **306,898** | **3,570** | **124.3×** | `c8a2b3912c` |

Three concrete facts jump out of this table:
1. **Exact historical reproduction & byte-for-byte soundness:** On `3005ef40`, `cubicaltt-upstream` reproduces Mörtberg's exact published counts (`545,101` for `ikj` and `438,692` for `jki`). Across all four pairs above and all 11 regression/face tests (`circle-winding`, `gum`, `hopf-base`, `hopf-square`, `prefix2..4`, `diagonal`, `ignored`, `observed`, `turn`), `cubicaltt-dag` produces **byte-for-byte identical normal-form DAGs** (`nf_sha256`).
2. **Zero heap sharing in upstream GHC:** In every upstream `fibContrHopfThree` run, `heap_vhcomp == tree_vhcomp` (`550,308 == 550,308` and `443,899 == 443,899`). GHC's lazy thunk sharing shares *zero* `VHComp` nodes in the final value because face restrictions and nominal dimension swaps rebuild fresh `Val` wrappers down every tube branch.
3. **Genuine $124\times\text{–}150\times$ α-DAG compression in the normal form:** Quotienting the final normal form modulo bound-dimension α-equivalence collapses `550,308` `VHComp` nodes down to **`3,676`** unique `VHComp` subterms (`12,487` total DAG records across all constructors) on `ikj`, and `443,899` down to **`3,570`** (`12,288` total DAG records) on `jki`. The massive subterm duplication predicted by the cubical tube combinatorics is physically present in real `cubicaltt` normal forms.

---

## 3. Finding 2: All Six Axis Orders Under Bolt-On Nominal Memoisation

*The timeouts for `kij` and `kji` in this table are an effect of the 180 s window on a box at load 240 to 310, not of the term: both finish in about 73 s of CPU when the box is quiet. Only `ijk` and `jik` remain unfinished.*

Next, we ran all six axis orders (`ijk, ikj, jik, jki, kij, kji`) under the 8 GiB / zero-swap cgroup cap (`180s` standard benchmark window, plus `900s`–`3600s` extended windows; note the shared host ran at load average ~240–310, so `180` wall seconds delivered `46.7–68.3` user CPU seconds):

| Axis order | `upstream` (180s) status / user CPU / RSS | `dag` (180s) status / user CPU / RSS | `dag` `eval` hits / misses | `dag` `normal` hits / misses | `dag` `supportSkip` skips / checks | `dag` `hcomp` + `transGlue` hits / misses |
|---|---|---|---|---|---|---|
| `ijk` | timeout (`68.3s`, `1,906 MiB`) | timeout (`49.5s`, `1,039 MiB`) | `39,131 / 71,511` (`35.4%`) | `340,740 / 244,196` (`58.3%`) | `848,293 / 304,767` (`73.6%`) | **`0 / 263,324`** |
| `ikj` | **success** (`85.7s`, `1,571 MiB`) | timeout at `63.4s` CPU; **success** at `212.2s` CPU (`1,758 MiB`) | `286,152 / 407,954` (`41.2%` full) | `636,787 / 436,408` (`59.3%` full) | `1,983,382 / 828,278` (`70.5%` full) | **`0 / 644,187`** (full) |
| `jik` | timeout (`61.6s`, `1,907 MiB`) | timeout (`60.1s`, `1,050 MiB`) | `39,481 / 70,968` (`35.7%`) | `421,191 / 300,047` (`58.4%`) | `992,372 / 337,984` (`74.6%`) | **`0 / 306,748`** |
| `jki` | **success** (`95.1s`, `1,607 MiB`) | timeout at `61.6s` CPU; **success** at `191.7s` CPU (`1,340 MiB`) | `236,412 / 386,686` (`37.9%` full) | `562,130 / 393,462` (`58.8%` full) | `1,779,279 / 762,761` (`70.0%` full) | **`0 / 592,759`** (full) |
| `kij` | timeout (`60.5s`, `2,141 MiB`) | timeout (`60.9s`, `1,088 MiB`) | `64,370 / 105,686` (`37.9%`) | `481,278 / 291,282` (`62.3%`) | `940,719 / 268,366` (`77.8%`) | **`0 / 224,283`** |
| `kji` | timeout (`46.7s`, `2,164 MiB`) | timeout (`60.5s`, `830 MiB`) | `63,456 / 99,500` (`38.9%`) | `414,175 / 249,993` (`62.4%`) | `846,649 / 249,019` (`77.3%`) | **`0 / 210,279`** |

*(Zero cgroup OOM kills occurred in any 8 GiB run; projected-environment variants on `ijk..kji` also timed out at 540s wall.)*

### Why `cubicaltt-dag` Halves RSS and Cuts Heap `VHComp`s by ~35%, Yet Does Not Rescue `ijk, jik, kij, kji`

The telemetry counters isolate the exact mechanism—and give a **negative result** against naive bolt-on memoisation in a lazy nominal evaluator:

1. **Where bolt-on memoisation succeeds (`eval`, `normal`, `supportSkip`, RSS):**
   - Trimming lexical/dimension environments (`Capture.environment`) yields a **35%–41% hit rate** on `eval` (`286,152` hits on `ikj`).
   - Memoising readback (`normal`) yields a **58%–62% hit rate** (`636,787` hits on `ikj`).
   - 64-bit dimension Bloom summaries (`supportSkip`) bypass **70%–78%** of vacuous nominal restrictions/swaps (`1.98M` skips on `ikj`), cutting 180s memory growth from `~2.15 GiB` down to `~0.83–1.09 GiB` and reducing final heap `VHComp` objects by `36.9%` (`550,308 -> 347,337` on `ikj`) and `30.9%` (`443,899 -> 306,898` on `jki`).
2. **Where bolt-on memoisation completely misses (`hcomp = 0` hits, `transGlue = 0` hits):**
   - Across `641,569` `hcomp` calls and `2,618` `transGlue` calls on `ikj`, **`cubicaltt-dag` recorded literally zero cache hits (`0` hits)**—even though synthetic unit checks (`checks/MemoChecks.hs`) confirm the `hcomp` and `transGlue` tables hit when given identical arguments!
   - Two structural properties of `cubicaltt`'s nominal call-by-need evaluator prevent `hcomp` and `transGlue` from ever seeing key equality across distinct branches:
     1. **Fresh nominal dimension serials (`fresh () -> Gen n`):** Every `HComp`, `HFill`, `comp`, `fill`, and `transGlue` site mints a globally fresh nominal `Name` (`Gen n`, where `n` increments monotonically) and substitutes it into its tube closures (`mapSystem (@@@ i)` or `fwd i ... (transposeVal i j ual)`). Two α-equivalent `hcomp` problems along sibling cube faces therefore arrive with different bound axis IDs `Gen n₁ ≠ Gen n₂`.
     2. **Lazy GHC thunk `StableName`s vs canonical value IDs:** To avoid forcing discarded tube walls in a lazy evaluator, `boxRequest` keys on `nodeID a`, `nodeID u`, and `wallsID ws`—which take `StableName`s of *unevaluated Haskell closures* (`Pending` / `Renamed` / `fwd` thunks) rather than hash-consed α-canonical normal IDs. Even when two thunks eventually normalize to one of the `3,676` unique `VHComp` subterms, their unevaluated closure `StableName`s are distinct, so `hcomp` and `transGlue` miss 100% of the time while paying `unsafePerformIO` + `StableName` lookup overhead (`85.7s -> 212.2s` user CPU on `ikj`).

---

## 4. Architectural Conclusion

The two halves of this experiment close the loop between [`src/cubical.rs`](../src/cubical.rs) and `mortberg/cubicaltt`:

- **The sharing opportunity on real `fibContrHopfThree(test0To4)` is real and enormous ($124\times\text{–}150\times$):** only `3,676` (for `ikj`) and `3,570` (for `jki`) α-distinct `VHComp` subterms exist inside the half-million-node normal forms, and upstream `cubicaltt` shares none of them on the GHC heap.
- **Retrofitting `StableName` memoisation onto a lazy nominal `Gen n` evaluator cannot tap the `hcomp`/`transGlue` bottleneck:** lazy thunk identities and fresh nominal dimension serials defeat `hcomp`/`transGlue` key equality (`0` hits), and it does not help `ijk` or `jik`, the two orders upstream cannot finish in 20 GB.
- **What an evaluator actually needs to harvest that $150\times$ factor:** values and systems themselves must be **interned modulo bound-dimension α-renaming** (via de Bruijn dimension levels or canonical nominal shifts at construction time, paired with canonical cofibration/face BDDs as in `src/cubical.rs` and `obend`), so two α-equivalent `hcomp` / `transGlue` problems share the exact same integer `ValId` *before* unfolding their tube compositions.

---

## 5. Wave three: keys up to renaming, and what they showed

Files and numbers: [`experiments/cubicaltt-sharing/canon/`](../experiments/cubicaltt-sharing/canon/RESULTS.md).

- The two earlier `rc=143` exits on `ijk` and `jik` were the kernel's cgroup out-of-memory killer at the 8 GB cap, found in the system journal; no outside SIGTERM was involved.
- Keys taken up to renaming of bound dimension names, with fresh names chosen relative to the support of each problem, make the `hcomp`, `comp` and `trans`/`transGlue` tables hit (45,227, 63,238 and 132,801 hits on `ikj` when stopped) where the StableName keys scored 0. That evaluator did not finish `ikj` in 600 s, so it is slower than upstream and its output is unverified; it is on a wip branch.
- Section 4's last bullet is too strong. Counting distinct problems up to renaming of all names gives 124,399 distinct `hcomp` problems on `ikj` against 3,676 `hcomp` classes in the normal form. The 150-fold redundancy is in the result; the intermediate problems that build it are mostly distinct, so interning values and memoising Kan operations on those keys does not by itself harvest it.
- A readback that interns the normal form reproduces upstream's `ikj` normal form byte for byte and holds its 550,308 `hcomp` nodes as 3,251 heap nodes, at four times the CPU and no memory saving on that order. Its runs on `ijk` and `jik` were stopped early and show nothing.
