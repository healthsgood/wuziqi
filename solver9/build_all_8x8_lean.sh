#!/usr/bin/env bash
set -euo pipefail
# Emit and compile all 9 remaining 8x8 pure-kernel reps (W00 is already built!)
# Then compile Wuziqi.EightByEightPure and print axioms!
for tag in 11 22 33 10 20 21 30 31 32; do
  cert="/Users/hkk/code/toys/wuziqi/solver9/vc8_${tag}.txt"
  if [ ! -f "$cert" ]; then
    echo "MISSING $cert — aborting!"
    exit 1
  fi
  echo ">>> [$(date +%H:%M:%S)] EMITTING W${tag} from $cert <<<"
  python3 /Users/hkk/code/toys/wuziqi/solver9/emit_8x8_cover.py "$cert" 16 "$tag"
  echo ">>> [$(date +%H:%M:%S)] BUILDING Wuziqi.EightByEightPure.W${tag} <<<"
  (cd /Users/hkk/code/toys/wuziqi/lean && lake build "Wuziqi.EightByEightPure.W${tag}")
  echo ">>> [$(date +%H:%M:%S)] DONE W${tag}! <<<"
done

echo ">>> [$(date +%H:%M:%S)] BUILDING AGGREGATOR Wuziqi.EightByEightPure <<<"
cd /Users/hkk/code/toys/wuziqi/lean
lake build Wuziqi.EightByEightPure
lake env lean --stdin <<'EOF'
import Wuziqi.EightByEightPure
#print axioms Wuziqi.exists_drawPos_8x8_pure
EOF
echo "=== [$(date +%H:%M:%S)] 8x8 PURE-KERNEL PROOF CLOSED! ==="
