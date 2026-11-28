#!/usr/bin/env bash
# one.sh <tag> <tree> <order> <mem> <timeout> <core> [rts opts...]
# Runs one normalisation in its own swarm-build scope; records everything under runs/<tag>-<order>.
set -u
tag=$1 tree=$2 order=$3 mem=$4 tmo=$5 core=$6; shift 6
base=$(cd "$(dirname "$0")" && pwd)
d=$base/runs/$tag-$order
mkdir -p "$d"
export CUBICAL_NF="$d/nf.dag" LC_ALL=C
date -u --iso-8601=seconds > "$d/started"
sha256sum "$tree/cubical" > "$d/binary.sha256"
echo "$mem $tmo core=$core rts=$*" > "$d/params"
SWARM_MEM_MAX=$mem swarm-build taskset -c "$core" bash -c "
  cd \"\$1\"; d=\$2; shift 2
  group=/sys/fs/cgroup\$(cut -d: -f3 /proc/self/cgroup)
  /usr/bin/time -v -o \"\$d/time.log\" timeout --kill-after=5s $tmo ./cubical examples/brunerie3.ctt -e \":n fibContrHopfThree test0To4_rot$order\" \"\$@\" > \"\$d/eval.log\" 2>&1 &
  w=\$!
  # sample cgroup stats while running: an OOM kill takes the scope down with it
  while kill -0 \$w 2>/dev/null; do cat \"\$group/memory.peak\" > \"\$d/memory.peak\" 2>/dev/null; cat \"\$group/memory.events\" > \"\$d/memory.events\" 2>/dev/null; sleep 2; done
  wait \$w; rc=\$?
  cat \"\$group/memory.peak\" > \"\$d/memory.peak\"; cat \"\$group/memory.events\" > \"\$d/memory.events\"
  exit \$rc
" _ "$tree" "$d" "$@" > "$d/scope.log" 2>&1
echo $? > "$d/exit"
date -u --iso-8601=seconds > "$d/finished"
