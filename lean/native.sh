#!/usr/bin/env bash
# Load the compiled modules in dependency order for the full projection sweeps.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
lake build Mondrian.Run:dynlib
lib=.lake/build/lib/lean
args=()
case "$(uname -s)" in
  Linux*) ext=so ;;
  Darwin*) ext=dylib ;;
  *) ext=dll ;;
esac
for name in Basic Cover Perfect Host HostCorners Balance Divisors Grid Proposal GraphBase Filter Sweep Newton Terminal Matching Normalize Certify Run; do
  path="$lib/mondrian_Mondrian_${name}.$ext"
  if [[ ! -f "$path" ]]; then
    echo "No compiled module at $path. Falling back to Lean's interpreter."
    args=()
    break
  fi
  args+=("--load-dynlib=$path")
done
lake env lean "${args[@]}" -o "$lib/Minimum.olean" Minimum.lean
