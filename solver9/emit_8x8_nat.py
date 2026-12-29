#!/usr/bin/env python3
"""Emit 4x-FASTER PURE LEAN 4 KERNEL proof modules for `8×8` using `BitCert8Nat`!
(`Nat` bitmasks + lockstep witness index = 10.9 ms/leaf, 0 sorry, 0 native_decide!)
"""
import os, sys, shutil

LEAN_ROOT = "/Users/hkk/code/toys/wuziqi/lean/Wuziqi/EightByEightPure"

# Exact 96 lineMasks8Lit matching BitCert8Nat.lineMasks8Lit!
MASKS = [
  31, 4311810305, 68853957121, 62, 8623620610, 137707914242, 124, 17247241220, 275415828484, 248, 34494482440,
  550831656968, 68988964880, 4328785936, 137977929760, 8657571872, 275955859520, 17315143744, 551911719040, 34630287488,
  7936, 1103823438080, 17626613022976, 15872, 2207646876160, 35253226045952, 31744, 4415293752320, 70506452091904, 63488,
  8830587504640, 141012904183808, 17661175009280, 1108169199616, 35322350018560, 2216338399232, 70644700037120,
  4432676798464, 141289400074240, 8865353596928, 2031616, 282578800148480, 4512412933881856, 4063232, 565157600296960,
  9024825867763712, 8126464, 1130315200593920, 18049651735527424, 16252928, 2260630401187840, 36099303471054848,
  4521260802375680, 283691315101696, 9042521604751360, 567382630203392, 18085043209502720, 1134765260406784,
  36170086419005440, 2269530520813568, 520093696, 72340172838010880, 1155177711073755136, 1040187392, 144680345676021760,
  2310355422147510272, 2080374784, 289360691352043520, 4620710844295020544, 4160749568, 578721382704087040,
  9241421688590041088, 1157442765408174080, 72624976666034176, 2314885530816348160, 145249953332068352,
  4629771061632696320, 290499906664136704, 9259542123265392640, 580999813328273408, 133143986176, 266287972352,
  532575944704, 1065151889408, 34084860461056, 68169720922112, 136339441844224, 272678883688448, 8725724278030336,
  17451448556060672, 34902897112121344, 69805794224242688, 2233785415175766016, 4467570830351532032, 8935141660703064064,
  17870283321406128128
]

def make_wit(defn, ps):
    pms = [(1 << u) | (1 << v) for u, v in ps]
    wit = []
    for L in MASKS:
        if L & defn:
            wit.append(0)
        else:
            idx = -1
            for i, pm in enumerate(pms):
                if (L & pm) == pm:
                    idx = i; break
            assert idx >= 0, f"uncovered line {L} for defn={defn}"
            wit.append(idx)
    return wit

def parse_node(it):
    line = next(it).split()
    if line[0] == "P":
        w = int(line[1]); np = int(line[2])
        ps = [(int(line[3+2*k]), int(line[4+2*k])) for k in range(np)]
        return ("P", w, ps)
    elif line[0] == "S":
        w = int(line[1]); nr = int(line[2])
        reps = []
        for _ in range(nr):
            bl = next(it).split()
            assert bl[0] == "B", bl
            reps.append((int(bl[1]), parse_node(it)))
        return ("S", w, reps)
    raise ValueError(f"bad token: {line}")

def parse_cert(path):
    with open(path) as f:
        lines = f.read().splitlines()
    it = iter(lines)
    r0, c0, w1, nst = map(int, next(it).split())
    states = {}
    for _ in range(nst):
        sl = next(it).split()
        assert sl[0] == "STATE", sl
        fw, fb = int(sl[1]), int(sl[2])
        states[(fw, fb)] = parse_node(it)
    return r0, c0, w1, states

def canon_diag(m):
    r = 0
    while m:
        lsb = m & -m
        i = lsb.bit_length() - 1
        m ^= lsb
        r |= 1 << ((i % 8) * 8 + (i // 8))
    return r

def emit_node_lemma(name, fw, fb, node, out, lem_counter, depth=0):
    assert node[0] == "S"
    w, reps = node[1], node[2]
    fw2 = fw | (1 << w)
    child_names = {}
    for b, sub in reps:
        fb2 = fb | (1 << b)
        if sub[0] == "S":
            lid = lem_counter[0]; lem_counter[0] += 1
            cname = f"{name}_c{lid}"
            emit_node_lemma(cname, fw2, fb2, sub, out, lem_counter, depth + 1)
            child_names[b] = cname
    vis = "theorem" if depth == 0 else "private theorem"
    out.append(f"set_option maxHeartbeats 16000000 in")
    out.append(f"{vis} {name} : ¬ Wins .black (toBoard {fb} {fw}) .white := by")
    out.append(f"  apply step_sound lineMasks8Lit_eq (d := {w}) (by rfl) (by decide) (by rfl) (by rfl)")
    out.append(f"  intro m hm hfree")
    out.append(f"  match m, hm with")
    rep_map = {b: sub for b, sub in reps}
    for b in range(64):
        if b in rep_map:
            sub = rep_map[b]
            if sub[0] == "P":
                _, sw, sps = sub
                wit = make_wit(fw2 | (1 << sw), sps)
                ps_lit = "[" + ",".join(f"({u},{v})" for u, v in sps) + "]"
                w_lit = "[" + ",".join(str(x) for x in wit) + "]"
                out.append(f"  | {b}, _ => exact stepPair_sound lineMasks8Lit_eq (d := {sw}) (by rfl) (by decide) (by rfl) (by rfl) (ps := {ps_lit}) (wit := {w_lit}) (by rfl)")
            else:
                out.append(f"  | {b}, _ => exact {child_names[b]}")
        else:
            out.append(f"  | {b}, _ => cases hfree")
    out.append(f"  | m + 64, hm => omega\n")

def generate_rep(path, shards=16):
    r0, c0, w1, states = parse_cert(path)
    tag = f"{r0}{c0}"
    rep_dir = os.path.join(LEAN_ROOT, f"W{tag}")
    if os.path.isdir(rep_dir):
        shutil.rmtree(rep_dir)
    os.makedirs(rep_dir, exist_ok=True)
    keys = sorted(states.keys())
    diag_sym = (r0 == c0)

    key_to_lem = {}
    shard_items = [[] for _ in range(shards)]
    for idx, k in enumerate(keys):
        sh = idx % shards
        lnm = f"s_{idx}"
        key_to_lem[k] = (sh, lnm)
        shard_items[sh].append((lnm, k[0], k[1], states[k]))

    for sh in range(shards):
        out = [
            "import Wuziqi.BitCert8Nat",
            f"namespace Wuziqi.EightByEightPure.W{tag}.S{sh}",
            "open Wuziqi.BitCert8Nat",
            "set_option maxHeartbeats 16000000",
            "",
        ]
        lc = [0]
        for lnm, fw, fb, node in shard_items[sh]:
            emit_node_lemma(lnm, fw, fb, node, out, lc, depth=0)
        out.append(f"end Wuziqi.EightByEightPure.W{tag}.S{sh}")
        with open(os.path.join(rep_dir, f"S{sh}.lean"), "w") as f:
            f.write("\n".join(out) + "\n")
    print(f"W{tag}: wrote {shards} BitCert8Nat shards ({len(keys)} r2 lemmas)")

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
        f"  apply not_blackWin_of_bit (i := {r0*8+c0}) (by decide)",
        f"  apply step_sound lineMasks8Lit_eq (d := {w1}) (by rfl) (by decide) (by rfl) (by rfl)",
        f"  intro b1 hb1 hfree1",
        f"  match b1, hb1 with",
    ]
    for b1 in range(64):
        if (fw1 | fb0) & (1 << b1):
            top.append(f"  | {b1}, _ => cases hfree1")
            continue
        fb1 = fb0 | (1 << b1)
        w2 = (3*8+4 if (b1==4*8+4 or w1==4*8+4) else 4*8+4)
        if (b1==3*8+4 or w1==3*8+4) and (b1==4*8+4 or w1==4*8+4):
            w2 = 4*8+3
        fw2 = fw1 | (1 << w2)
        top.append(f"  | {b1}, _ =>")
        top.append(f"    apply step_sound lineMasks8Lit_eq (d := {w2}) (by rfl) (by decide) (by rfl) (by rfl)")
        top.append(f"    intro b2 hb2 hfree2")
        top.append(f"    match b2, hb2 with")
        for b2 in range(64):
            if (fw2 | fb1) & (1 << b2):
                top.append(f"    | {b2}, _ => cases hfree2")
                continue
            fb2 = fb1 | (1 << b2)
            if (fw2, fb2) in key_to_lem:
                sh, lnm = key_to_lem[(fw2, fb2)]
                top.append(f"    | {b2}, _ => exact S{sh}.{lnm}")
            else:
                assert diag_sym and w2 == 4*8+4, f"missing {(fw2, fb2)}"
                dfw, dfb = canon_diag(fw2), canon_diag(fb2)
                sh, lnm = key_to_lem[(dfw, dfb)]
                top.append(f"    | {b2}, _ => exact not_wins_transpose_iff (opp' := {dfb}) (defn' := {dfw}) (by decide) (by decide) S{sh}.{lnm}")
        top.append(f"    | b2 + 64, hb2 => omega")
    top += [f"  | b1 + 64, hb1 => omega", "", f"end Wuziqi.EightByEightPure.W{tag}"]
    with open(os.path.join(LEAN_ROOT, f"W{tag}.lean"), "w") as f:
        f.write("\n".join(top) + "\n")
    print(f"W{tag}: wrote aggregator W{tag}.lean")

if __name__ == "__main__":
    generate_rep(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 16)
