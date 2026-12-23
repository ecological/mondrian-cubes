#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
python3 data.py
# Build the largest certificate families in sequence to limit peak RAM.
lake build Mondrian.Products12
lake build Mondrian.Products13
lake build Mondrian.Kernel10
lake build Mondrian
lake env lean Audit.lean
bash native.sh
lake env lean AuditMinimum.lean
if [[ "${1:-}" == "--replay" ]]; then
  lake env leanchecker -v Mondrian Minimum
fi
