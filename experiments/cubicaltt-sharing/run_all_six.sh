#!/usr/bin/env bash
# Run on Linux from the experiment directory. One fresh scope per input.
set -euo pipefail
root=${CTT_ROOT:-$HOME/cubicaltt-exp}
here=$(cd "$(dirname "$0")" && pwd)
self="$here/$(basename "$0")"
if [[ ${1:-} == --prepare ]]; then
  exec bash "$here/prepare.sh" "$here"
fi
cd "$root"
out=${CTT_RESULTS:-"$root/runs/$(date -u +%Y%m%dT%H%M%SZ)-$$"}
mkdir -p "$out"
if [[ ${1:-} == --one ]]; then
  shift
  variant=$1 order=$2 mem=$3 file=$4 expr=$5
  dest="$out/$variant-$order-$mem"
  mkdir "$dest"
  dest=$(realpath "$dest")
  export CTT_TIMEOUT=${CTT_TIMEOUT:-180s}
  export CUBICAL_NF="$dest/nf.dag" LC_ALL=${CTT_LOCALE:-C}
  exe="$root/cubicaltt-$variant/cubical"
  unit="ctt-$variant-$order-$mem-$$"
  date -u --iso-8601=seconds >"$dest/started"
  sha256sum "$exe" >"$dest/binary.sha256"
  printf '%s\n' "$CTT_TIMEOUT" >"$dest/deadline"
  printf '%s\n' "$expr" >"$dest/input"
  printf '%s\n' "$unit.scope" >"$dest/unit"
  # Keep time outside the scope as well, to survive a cgroup-wide kill.
  set +e
  /usr/bin/time -v -o "$dest/outer.time" systemd-run --user --scope --quiet \
    --expand-environment=no --unit="$unit" -p MemoryMax="$mem" -p MemorySwapMax=0 \
    bash -c '
      set -u
      cd "$1"
      d=$2
      echo "$$" >"$d/scope.pid"
      group=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)
      cat "$group/memory.max" >"$d/memory.max"
      cat "$group/memory.swap.max" >"$d/memory.swap.max"
      /usr/bin/time -v -o "$d/time.log" timeout --kill-after=5s "$CTT_TIMEOUT" bash -c '\''
        echo "$$" >"$1/evaluator.pid"
        exec "$2" "$3" -e ":n $4"
      '\'' _ "$d" "$3" "$4" "$5" >"$d/eval.log" 2>&1
      rc=$?
      cat "$group/memory.events" >"$d/memory.events"
      cat "$group/memory.peak" >"$d/memory.peak"
      exit "$rc"
    ' _ "$root/cubicaltt-$variant" "$dest" "$exe" "$file" "$expr" >"$dest/scope.log" 2>&1
  rc=$?
  set -e
  echo "$rc" >"$dest/exit"
  status=error
  if [[ -f $dest/memory.events ]] && awk '$1=="oom_kill" && $2>0 {k=1} END {exit !k}' "$dest/memory.events"; then status=oom
  elif [[ $rc == 137 ]] && journalctl --user -b -u "$unit.scope" --no-pager | rg -iq 'oom|out of memory'; then status=oom
  elif [[ $rc == 124 ]]; then status=timeout
  elif [[ $rc == 0 ]] && rg -q '^structural_nodes=' "$dest/eval.log" && rg -q '^File loaded\.' "$dest/eval.log" && ! rg -q 'Type checking failed|Could not type-check' "$dest/eval.log"; then status=success
  fi
  echo "$status" >"$dest/status"
  echo "$variant $order $mem $status"
  [[ $status != error ]]
  exit
fi
export CTT_RESULTS="$out"
if [[ ${1:-} == --verify ]]; then
  # The pinned evaluator is used for both versions of the input file.
  mkdir -p "$out/source"
  old_file="$(realpath "$out/source")/brunerie3.ctt"
  git -C "$root/cubicaltt-upstream" show 3005ef40:examples/brunerie3.ctt >"$old_file"
  for v in upstream dag; do
    for o in ikj jki; do
      expr="fibContrHopfThree test0To4_rot$o"
      for revision in pinned historical; do
        label="$revision-$o"
        file=examples/brunerie3.ctt
        if [[ $revision == historical ]]; then file=$old_file; fi
        CTT_TIMEOUT=${CTT_VERIFY_TIMEOUT:-3600s} "$self" --one "$v" "$label" 8G "$file" "$expr"
        dest="$out/$v-$label-8G"
        [[ $(cat "$dest/status") == success ]]
        if [[ $v == dag ]]; then cmp "$out/upstream-$label-8G/nf.dag" "$dest/nf.dag"; fi
      done
    done
  done
  exit 0
fi
if [[ $# == 0 ]]; then set -- upstream dag; fi
rc=0
for v in "$@"; do
  for order in ijk ikj jik jki kij kji; do
    expr="fibContrHopfThree test0To4_rot$order"
    "$self" --one "$v" "$order" 8G examples/brunerie3.ctt "$expr" || rc=1
    dest="$out/$v-$order-8G"
    if [[ $v == dag ]] && { [[ $(cat "$dest/status") == oom ]] ||
        { [[ -f $dest/memory.events ]] && awk '$1=="max" && $2>0 {k=1} END {exit !k}' "$dest/memory.events"; }; }; then
      "$self" --one "$v" "$order" 24G examples/brunerie3.ctt "$expr" || rc=1
    fi
  done
done
exit "$rc"
