#!/usr/bin/env bash
# Used by run_all_six.sh --prepare. Paths here are for Linux cgroup v2 hosts.
set -euo pipefail
root=${CTT_ROOT:-$HOME/cubicaltt-exp}
prefix=${GHCUP_PREFIX:-$HOME}
patches=${1:-"$PWD"}
patches=$(realpath "$patches")
mkdir -p "$root"/{pids,logs,tmp,tools/debs}
cd "$root"
job=prepare-$$
exec systemd-run --user --scope --quiet --expand-environment=no --unit="ctt-$job" \
  -p MemoryMax=6G -p MemorySwapMax=0 bash -s -- "$root" "$prefix" "$patches" "$job" <<'SETUP'
set -euo pipefail
root=$1 prefix=$2 patches=$3
echo "$$" >"$root/pids/$4.pid"
export GHCUP_INSTALL_BASE_PREFIX="$prefix" TMPDIR="$root/tmp" CTT_ROOT="$root"
export PATH="$prefix/.ghcup/bin:$root/tools/usr/bin:$PATH"
if [[ ! -x "$prefix/.ghcup/bin/ghcup" ]]; then
  curl -fsSL --retry 3 https://get-ghcup.haskell.org -o "$root/bootstrap.sh"
  BOOTSTRAP_HASKELL_MINIMAL=1 BOOTSTRAP_HASKELL_NONINTERACTIVE=1 \
    env -u BOOTSTRAP_HASKELL_ADJUST_BASHRC bash "$root/bootstrap.sh"
fi
if [[ ! -x "$prefix/.ghcup/bin/ghc-9.6.7" ]]; then ghcup install ghc 9.6.7; fi
if [[ ! -x "$prefix/.ghcup/bin/cabal-3.16.1.0" ]]; then ghcup install cabal 3.16.1.0; fi
export GHC="$prefix/.ghcup/bin/ghc-9.6.7"
cd "$root/tools/debs"
apt download bnfc=2.9.6.1-1 alex=3.5.4.0-1 happy=2.1.7-2 haskell-happy-lib-data=2.1.7-3
for pkg in bnfc_*.deb alex_*.deb happy_*.deb haskell-happy-lib-data_*.deb; do dpkg-deb -x "$pkg" ..; done
cd "$root/tools"
if [[ ! -d prettyprinter-1.7.1 ]]; then
  curl -fsSL --retry 3 https://hackage-content.haskell.org/package/prettyprinter-1.7.1.tar.gz | tar -xz
fi
cd "$root"
pin=6f4b9609f0ed601ccfff39c4f6bf0f75432e9365
for variant in upstream dag; do
  dest="$root/cubicaltt-$variant"
  patch="$patches/cubicaltt-dag.patch"
  if [[ $variant == upstream ]]; then patch="$patches/upstream-observer.patch"; fi
  if [[ ! -d "$dest" ]]; then
    git clone --quiet --branch pi4s3_nobug https://github.com/mortberg/cubicaltt.git "$dest"
    git -C "$dest" checkout --quiet "$pin"
    if [[ $variant == dag ]]; then git -C "$dest" switch -c alchemy-dag; fi
  fi
  cd "$dest"
  if git apply --reverse --check "$patch" 2>/dev/null; then :
  else
    [[ $(git rev-parse HEAD) == "$pin" ]]
    git apply --check "$patch"
    git apply "$patch"
  fi
  ./build-exp.sh
done
SETUP
