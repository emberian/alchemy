# `mortberg/cubicaltt` Sharing & Memoisation Experiment

Reproducible patches, cgroup runner scripts, and collected telemetry for [`notes/07-cubicaltt-fibcontr-experiment.md`](../../notes/07-cubicaltt-fibcontr-experiment.md).

## Contents

- [`upstream-observer.patch`](upstream-observer.patch): Minimal post-evaluation observer (`Observe.hs`) against `mortberg/cubicaltt` (`branch pi4s3_nobug`, commit `6f4b9609f0ed601ccfff39c4f6bf0f75432e9365`) measuring `tree_vhcomp`, `heap_vhcomp`, `alpha_dag_vhcomp`, and normal-form SHA-256 without altering `Eval.hs`.
- [`cubicaltt-dag.patch`](cubicaltt-dag.patch): Adds `Memo.hs`, `Capture.hs`, `Requests.hs`, `Observe.hs`, `checks/MemoChecks.hs`, and `checks/memoFaces.ctt` to `6f4b9609f0ed601ccfff39c4f6bf0f75432e9365`.
- [`prepare.sh`](prepare.sh): Clones `mortberg/cubicaltt` at `6f4b9609f0ed601ccfff39c4f6bf0f75432e9365`, applies both patches into `cubicaltt-upstream` and `cubicaltt-dag`, and compiles with GHC `9.6.7` (`-O2 -fno-full-laziness -fno-cse`).
- [`run_all_six.sh`](run_all_six.sh): Executes `fibContrHopfThree test0To4_rot{ijk,ikj,jik,jki,kij,kji}` (and `--verify` against historical `3005ef405f4caaf6bfeda32669132c9ec16520dc`) inside isolated `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0` cgroups.
- [`results.json`](results.json): Structured timing, RSS, cgroup event, `VHComp` count, normal-form digest, and per-table hit/miss telemetry across all 40 runs.

## Reproducing on Linux

```sh
export CTT_ROOT="$PWD/ctt-work"
bash experiments/cubicaltt-sharing/run_all_six.sh --prepare
bash experiments/cubicaltt-sharing/run_all_six.sh --verify
bash experiments/cubicaltt-sharing/run_all_six.sh
```
