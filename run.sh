#!/usr/bin/env bash
# From this archive, generate a fresh proof run with no input lists.
set -euo pipefail
cd "$(dirname "$0")"
unset PART PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
work=$(mktemp -d "$PWD/run.XXXXXXXX")
echo "Fresh output in $work"
python3 verify.py >"$work/quick.log"
cmp "$work/quick.log" reference/quick.log
python3 reference/lift.py
python3 pegg/check.py >"$work/pegg.log"
cmp "$work/pegg.log" reference/pegg.log
g++ -O3 -std=c++17 minimum/axes.cpp -o "$work/axes"
(
 cd "$work"
 ./axes {4..15} >axis.log
 diff -u <(sed -E 's/ time=.*$//' ../reference/axis.log) <(sed -E 's/ time=.*$//' axis.log)
 python3 ../minimum/combine.py {4..15} >combine.log
 cmp combine.log ../reference/combine.log
 python3 ../minimum/classify.py {4..15} >pack.log
 cmp pack.log ../reference/pack.log
 for f in ../reference/class_*.csv; do cmp "$f" "$(basename "$f")"; done
 cat pack.log
)
echo 'Primary checks passed'
if [[ "${1:-}" == "--both" ]]; then
 python3 reaxis/count.py "$work/axis.log"
 g++ -O3 -std=c++17 reaxis/recount.cpp -lgmpxx -lgmp -o "$work/recount"
 "$work/recount" "$work" 15 >"$work/recount.log"
 python3 repack/crosscheck.py "$work" >"$work/crosscheck.log"
 diff -u repack/crosscheck.log "$work/crosscheck.log"
 echo 'Both implementations passed'
fi
