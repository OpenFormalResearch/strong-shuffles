#!/bin/sh
# Read existing local dependency snapshots. No downloads or toolchain installation.
set -eu
cd "$(dirname "$0")"
p="${PROOF_PACKAGES:-./.lake/packages}"
overlay="${MATHLIB_OVERLAY:-.build-mathlib}"
export LEAN_NUM_THREADS=1
export LEAN_PATH="${PROOF_BUILD:-.build}:${overlay}"
for package in mathlib batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible Cli
do
    if [ -d "$p/$package/.lake/build/lib/lean" ]; then
        LEAN_PATH="$LEAN_PATH:$p/$package/.lake/build/lib/lean"
    fi
done
exec python3 -B lock.py "${PROOF_LEAN:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean}" -j1 -DautoImplicit=false -DwarningAsError=true "$@"
