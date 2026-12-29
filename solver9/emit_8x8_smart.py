#!/usr/bin/env python3
"""Emit pure Lean 4 kernel modules from `sc8_XX.txt` (adaptive `w2(b1)` + `ValidCover` compression)!"""
import os, sys, shutil
sys.path.insert(0, "/Users/hkk/code/toys/wuziqi/solver9")
import emit_8x8_cover as ec

LEAN_ROOT = "/Users/hkk/code/toys/wuziqi/lean/Wuziqi/EightByEightPure"

def parse_smart_cert(path):
    with open(path) as f:
        lines = f.read().splitlines()
    it = iter(lines)
    r0, c0, w1, nb1, nst = map(int, next(it).split())
    w2_map = {}
    for _ in range(nb1):
        wl = next(it).split()
        assert wl[0] == "W2", wl
        w2_map[int(wl[1])] = int(wl[2])
    states = {}
    for _ in range(nst):
        sl = next(it).split()
        assert sl[0] == "STATE", sl
        fw, fb = int(sl[1]), int(sl[2])
        states[(fw, fb)] = ec.parse_node(it)
    return r0, c0, w1, w2_map, states

def generate_smart(path, shards=16, tag_override=None):
    r0, c0, w1, w2_map, states = parse_smart_cert(path)
    tag = tag_override if tag_override else f"{r0}{c0}"
    rep_dir = os.path.join(LEAN_ROOT, f"W{tag}")
    if os.path.isdir(rep_dir):
        shutil.rmtree(rep_dir)
    os.makedirs(rep_dir, exist_ok=True)
    keys = sorted(states.keys())
    diag_sym = (r0 == c0)

    tot_before = sum(ec.count_checks(states[k]) for k in keys)
    states = {k: ec.compress_node(states[k]) for k in keys}
    tot_after = sum(ec.count_checks(states[k]) for k in keys)
    print(f"W{tag}: compressed checkLeaf {tot_before} -> {tot_after} ({tot_before/max(1,tot_after):.2f}x!) across {len(keys)} r2 states")

    # Balance shards by checkLeaf count (greedy LPT) so all 16 cores finish together!
    weighted = sorted(((ec.count_checks(states[k]), idx, k) for idx, k in enumerate(keys)), reverse=True)
    shard_load = [0] * shards
    shard_items = [[] for _ in range(shards)]
    key_to_lem = {}
    for wt, idx, k in weighted:
        sh = min(range(shards), key=lambda s: shard_load[s])
        lnm = f"s_{idx}"
        key_to_lem[k] = (sh, lnm)
        shard_items[sh].append((lnm, k[0], k[1], states[k]))
        shard_load[sh] += wt
    print(f"W{tag}: shard loads min={min(shard_load)} max={max(shard_load)}")

    for sh in range(shards):
        out = [
            "import Wuziqi.BitCert8Cover",
            f"namespace Wuziqi.EightByEightPure.W{tag}.S{sh}",
            "open Wuziqi.BitCert8Nat Wuziqi.BitCert8Cover",
            "set_option maxHeartbeats 16000000",
            "",
        ]
        lc = [0]
        for lnm, fw, fb, node in shard_items[sh]:
            ec.emit_node_lemma(lnm, fw, fb, node, out, lc, depth=0)
        out.append(f"end Wuziqi.EightByEightPure.W{tag}.S{sh}")
        with open(os.path.join(rep_dir, f"S{sh}.lean"), "w") as f:
            f.write("\n".join(out) + "\n")

    fb0 = 1 << (r0 * 8 + c0)
    fw1 = 1 << w1
    top = [f"import Wuziqi.EightByEightPure.W{tag}.S{sh}" for sh in range(shards)]
    top += [
        "",
        f"namespace Wuziqi.EightByEightPure.W{tag}",
        "open Wuziqi.BitCert8Nat",
        "set_option maxHeartbeats 16000000",
        "",
        f"theorem not_blackWin : ¬ BlackWin 8 ({r0}, {c0}) := by",
        f"  apply not_blackWin_of_bit (i := {r0*8+c0}) (of_decide_eq_true rfl)",
        f"  apply step_sound lineMasks8Lit_eq (d := {w1}) rfl (of_decide_eq_true rfl) rfl rfl",
        "  intro b1 hb1 hfree1",
        "  match b1, hb1 with",
    ]
    for b1 in range(64):
        if (fw1 | fb0) & (1 << b1):
            top.append(f"  | {b1}, _ => cases hfree1")
            continue
        fb1 = fb0 | (1 << b1)
        w2 = w2_map[b1]
        fw2 = fw1 | (1 << w2)
        top.append(f"  | {b1}, _ =>")
        top.append(f"    apply step_sound lineMasks8Lit_eq (d := {w2}) rfl (of_decide_eq_true rfl) rfl rfl")
        top.append("    intro b2 hb2 hfree2")
        top.append("    match b2, hb2 with")
        for b2 in range(64):
            if (fw2 | fb1) & (1 << b2):
                top.append(f"    | {b2}, _ => cases hfree2")
                continue
            fb2 = fb1 | (1 << b2)
            if (fw2, fb2) in key_to_lem:
                sh, lnm = key_to_lem[(fw2, fb2)]
                top.append(f"    | {b2}, _ => exact S{sh}.{lnm}")
            else:
                assert diag_sym and w2 == 4*8+4, f"missing {(fw2, fb2)} for b1={b1}, w2={w2}, b2={b2}"
                dfw, dfb = ec.canon_diag(fw2), ec.canon_diag(fb2)
                sh, lnm = key_to_lem[(dfw, dfb)]
                top.append(f"    | {b2}, _ => exact not_wins_transpose_iff (opp' := {dfb}) (defn' := {dfw}) (by decide) (by decide) S{sh}.{lnm}")
        top.append("    | b2 + 64, hb2 => omega")
    top += ["  | b1 + 64, hb1 => omega", "", f"end Wuziqi.EightByEightPure.W{tag}"]
    with open(os.path.join(LEAN_ROOT, f"W{tag}.lean"), "w") as f:
        f.write("\n".join(top) + "\n")
    print(f"W{tag}: wrote aggregator W{tag}.lean ({shards} LPT-balanced shards)")

if __name__ == "__main__":
    generate_smart(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 16, sys.argv[3] if len(sys.argv) > 3 else None)
