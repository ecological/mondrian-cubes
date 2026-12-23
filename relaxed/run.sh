#!/usr/bin/env bash
# Optional stress test through n=14 with two filters removed.
set -euo pipefail
unset PART PYTHONOPTIMIZE
cd "$(dirname "$0")/.."
work=$(mktemp -d "$PWD/relaxed-run.XXXXXXXX")
echo "Fresh output in $work"
g++ -O3 -std=c++17 relaxed/relaxed.cpp -o "$work/relaxed"
cd "$work"
./relaxed {4..14} >axis.log
diff -u <(sed -E 's/ time=.*$//' ../relaxed/axis.log) <(sed -E 's/ time=.*$//' axis.log)
python3 ../minimum/combine.py {4..14} >combine.log
cmp combine.log ../relaxed/combine.log
python3 ../minimum/classify.py {4..14} >pack.log
cmp pack.log ../relaxed/pack.log
for f in ../reference/class_14_*.csv; do cmp "$f" "$(basename "$f")"; done
cat pack.log
echo 'Relaxed check passed'
