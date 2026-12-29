#!/usr/bin/env bash
set -e
# Fix solve8_cert fallback: add rem_d=5 cap=2000000 so EVERY rep hits FAIL=0!
for pair in "1 0" "1 1" "2 0" "2 1" "2 2" "3 0" "3 1" "3 2" "3 3"; do
  set -- $pair
  r=$1; c=$2
  out="/Users/hkk/code/toys/wuziqi/solver9/c8_${r}${c}.txt"
  if [ -f "$out" ]; then echo "SKIP existing $out"; continue; fi
  echo ">>> SOLVING 8x8 1.B($r,$c) <<<"
  /Users/hkk/code/toys/wuziqi/solver9/solve8_cert $r $c
done
