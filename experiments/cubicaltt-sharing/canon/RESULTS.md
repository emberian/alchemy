# Wave three: alpha-canonical interning in the cubicaltt fork

Base: `mortberg/cubicaltt`, branch `pi4s3_nobug`, commit `6f4b9609`, plus `../upstream-observer.patch`.
GHC 9.6.7, `-O2 -fno-full-laziness -fno-cse`. One core per run, each in its own memory-capped cgroup, on a
shared build box whose load was 4 to 40 during these runs, so wall times are not comparable across rows.
Term: `fibContrHopfThree test0To4_rot<order>` in `examples/brunerie3.ctt`.

## Files

- `Canon.hs`: summaries of values up to renaming of bound dimension names (a 128-bit hash plus the ordered
  list of free names, computed from the children's summaries), a class table, and a memo table keyed on
  the summary of a redex.
- `patch_nf.py` + `normal_nf.hs.frag`: leaves the evaluator alone and replaces readback by one that renames
  each dimension binder to its depth and interns every finished node (`CUBICAL_CANON=nf`).
- `patch_observe.py`: makes the observer linear in the interned normal form; it writes the same records.
- `one.sh`: runs one order in a capped scope and records time, peak memory and the cgroup's events.
- The variant that memoises `hcomp`, `comp`, `trans` (hence `transGlue`), fillers, `eval` and the nominal
  operations inside the evaluator is unfinished and is on branch `wip/cubicaltt-canon-memo`, not here.

## What ended the earlier ijk and jik runs

The 600 s upstream baseline recorded `rc=143` for `ijk` and `jik` with "sender not recorded". The system
journal shows the kernel's cgroup out-of-memory killer killing `cubical` at the 8 GB cap in both cases
(anonymous RSS 8.37 GB, about two and a half minutes in). The exit code 143 came from the wrapper being
taken down with its scope; the harness then found no `memory.events` to read. Nothing sent SIGTERM from
outside.

## Unpatched upstream

| order | cap | result | user s | peak |
|---|---|---|---:|---:|
| ikj | 8 GB | finished, 550,308 hcomps, 3,676 classes | 22.1 | 1.70 GB |
| jki | 8 GB | finished, 443,899 hcomps, 3,570 classes | 23.2 | 1.69 GB |
| kij | 8 GB | finished, 1,887,350 hcomps, 5,942 classes | 73.7 | 4.56 GB |
| kji | 8 GB | finished, 1,726,779 hcomps, 5,966 classes | 72.4 | 5.62 GB |
| ijk | 8 GB | killed at the cap | | 8 GB |
| jik | 8 GB | killed at the cap | | 8 GB |
| ijk | 20 GB | killed by the box's low-memory daemon at 17.2 GB RSS | 575 | 18.0 GB |
| jik | 20 GB | killed at the cap after 11 min 22 s | | 20 GB |

So four orders finish in under 6 GB, and `ijk` and `jik` need more than 20 GB or do not finish.

## Interned readback (`CUBICAL_CANON=nf`), order ikj

Finished; the normal-form file is byte-identical to upstream's (SHA-256 `58fe652327d5...`). The 550,308
hcomp nodes of the result are held as 3,251 heap nodes, in 4,097 classes over all constructors (1,591,194
intern hits, 4,097 misses). Cost: 89.9 s user against 22.1 s, peak 1.99 GB against 1.70 GB with a 256 MB
allocation area. On this order it buys nothing; a profile puts about 45% of the time in upstream's own
`occurs` test, not in interning.

Runs on `ijk` and `jik` (16 GB cap) were stopped after 3 min 21 s at wind-down, at 2.69 GB peak each.
They show nothing either way.

## Memo inside the evaluator (wip branch), order ikj

With keys taken up to renaming of bound names, and fresh names chosen as the least name above the support
of the problem, the tables do hit, where the earlier StableName keys scored 0 of 641,569. When the run was
stopped (600 s limit, not finished, 5.9 GB peak):

| table | hits | misses | distinct up to renaming free names too |
|---|---:|---:|---:|
| hcomp | 45,227 | 236,763 | 124,399 |
| comp | 63,238 | 108,132 | 71,367 |
| trans (includes transGlue) | 132,801 | 39,509 | 23,260 |
| eval of Kan terms and closure bodies | 224,918 | 252,108 | 168,016 |
| act (face and substitution) | 320,392 | 349,639 | 240,095 |

It did not finish `ikj`, which upstream finishes in 22 s, so it is slower and its output was never
compared with upstream's: it is unverified. The counts say why the 150-fold redundancy of the normal form
does not carry over: most intermediate Kan problems are distinct even up to renaming of every name
(124,399 distinct hcomp problems against 3,676 hcomp classes in the result). The redundancy is in the
result, not in the calls that build it.
