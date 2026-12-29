#!/usr/bin/env bash
set -e
for pair in "1 1" "2 2" "3 3" "1 0" "2 0" "2 1" "3 0" "3 1" "3 2"; do
  set -- $pair
  r=$1; c=$2
  out="/Users/hkk/code/toys/wuziqi/solver9/vc8_${r}${c}.txt"
  if [ -f "$out" ]; then echo "SKIP existing $out"; continue; fi
  echo ">>> SOLVING 8x8 VALID-COVER 1.B($r,$c) <<<"
  /Users/hkk/code/toys/wuziqi/solver9/solve8_cover $r $c 1
done
echo "=== ALL DONE ==="
ls -lh /Users/hkk/code/toys/wuziqi/solver9/vc8_*.txt
