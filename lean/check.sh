#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 data.py
lake build
lake env lean Audit.lean
if [[ "${1:-}" == "--replay" ]]; then
  LEAN_NUM_THREADS=1 lake env leanchecker -v Mondrian
fi
