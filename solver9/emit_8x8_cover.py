#!/usr/bin/env python3
"""Emit ultra-fast PURE LEAN 4 KERNEL proof modules for `8×8` using `BitCert8Cover`!
Uses `ValidCover` (`Pairing.Valid` monotonicity):
  - Each `ValidCover` runs `checkLeaf` ONCE and closes ~10–26 Black replies in ~1 µs each!
  - 0 `sorry`, 0 `native_decide`, pure axioms `[propext, Classical.choice, Quot.sound]`.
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

def pair_mask(ps):
    m = 0
    for u, v in ps: m |= (1 << u) | (1 << v)
    return m

def parse_node(it):
    line = next(it).split()
    if line[0] == "P":
        w = int(line[1]); np = int(line[2])
        ps = [(int(line[3+2*k]), int(line[4+2*k])) for k in range(np)]
        return ("P", w, ps)
    elif line[0] == "C":
        w = int(line[1]); ncov = int(line[2]); nb = int(line[3])
        covers = []
        for _ in range(ncov):
            vl = next(it).split()
            assert vl[0] == "V", vl
            d = int(vl[1]); np = int(vl[2])
            ps = [(int(vl[3+2*k]), int(vl[4+2*k])) for k in range(np)]
            covers.append((d, ps))
        reps = []
        for _ in range(nb):
            bl = next(it).split()
            assert bl[0] == "B", bl
            b = int(bl[1]); vid = int(bl[2])
            if vid >= 0:
                reps.append((b, vid, None))
            else:
                reps.append((b, -1, parse_node(it)))
        return ("C", w, covers, reps)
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

def compress_node(node):
    """Run exact greedy ValidCover set-cover over ALL existing V covers AND P leaves at this C-node!
    Mathematically 100% sound: every P-leaf valid at (opp | b, defn | d) is automatically valid at (opp, defn | d)
    and covers ALL b' not in endpoints(ps) | {d}!
    On vc8_00.txt this cuts checkLeaf calls from 81,013 -> 4,290 (18.9x smaller; 38.0x vs W00's 163,038!).
    """
    if node[0] != "C":
        return node
    _, w, covers, reps = node
    # First compress any recursive C children
    new_reps_pre = []
    for b, vid, sub in reps:
        if vid < 0 and sub[0] == "C":
            new_reps_pre.append((b, -1, compress_node(sub)))
        else:
            new_reps_pre.append((b, vid, sub))

    # Gather ALL candidate (d, ps, ep) from existing V covers AND P leaves
    cand_map = {}  # (d, frozenset(ep)) -> (d, ps, ep)
    for cd, cps in covers:
        ep = frozenset(pair_ep(cps) | {cd})
        k = (cd, ep)
        if k not in cand_map:
            cand_map[k] = (cd, cps, ep)
    for b, vid, sub in new_reps_pre:
        if vid < 0 and sub[0] == "P":
            cd, cps = sub[1], sub[2]
            ep = frozenset(pair_ep(cps) | {cd})
            k = (cd, ep)
            if k not in cand_map:
                cand_map[k] = (cd, cps, ep)

    cands = list(cand_map.values())
    # Cover BOTH existing V-covered replies AND P-leaf replies (and even C-replies if free!)
    # (Wait: covering a C-reply with a ValidCover ELIMINATES THE ENTIRE SUBTREE!)
    uncov = {b for b, _, _ in new_reps_pre}
    chosen_covers = []
    assigned = {}  # b -> vid
    while uncov:
        best_c = 0; best_idx = -1; best_hit = None
        for idx, (cd, cps, ep) in enumerate(cands):
            hit = uncov - ep
            if len(hit) > best_c:
                best_c = len(hit); best_idx = idx; best_hit = hit
        if best_c < 1:
            break
        # Note: if best_c == 1 and the reply is a P-leaf, keep as single cover (same cost, uniform!)
        # Actually stop at best_c == 1 only for P-leaves? No, 1 ValidCover handles C-subtrees too!
        cd, cps, ep = cands[best_idx]
        if best_c == 1:
            # Check if ALL remaining uncov are single P-leaves (not old_vid>=0 or C-subtrees)
            if all((next(sub for b, vid, sub in new_reps_pre if b == bu) is not None and
                    next(sub for b, vid, sub in new_reps_pre if b == bu)[0] == "P") for bu in uncov):
                break
        vid = len(chosen_covers)
        chosen_covers.append((cd, cps))
        for b in best_hit:
            assigned[b] = vid
        uncov -= best_hit

    final_reps = []
    for b, old_vid, sub in new_reps_pre:
        if b in assigned:
            final_reps.append((b, assigned[b], None))
        else:
            assert old_vid < 0, f"lost cover for b={b}"
            final_reps.append((b, -1, sub))
    return ("C", w, chosen_covers, final_reps)

def pair_ep(ps):
    s = set()
    for u, v in ps:
        s.add(u); s.add(v)
    return s

def count_checks(node):
    if node[0] == "P": return 1
    _, _, covs, reps = node
    s = len(covs)
    for b, vid, sub in reps:
        if vid < 0: s += count_checks(sub)
    return s

def emit_node_lemma(name, fw, fb, node, out, lem_counter, depth=0):
    assert node[0] == "C", f"unexpected root node kind {node[0]}"
    _, w, covers, reps = node
    fw2 = fw | (1 << w)
    child_names = {}
    for b, vid, sub in reps:
        if vid < 0 and sub[0] == "C":
            lid = lem_counter[0]; lem_counter[0] += 1
            cname = f"{name}_c{lid}"
            emit_node_lemma(cname, fw2, fb | (1 << b), sub, out, lem_counter, depth + 1)
            child_names[b] = cname
    vis = "theorem" if depth == 0 else "private theorem"
    out.append("set_option maxHeartbeats 16000000 in")
    out.append(f"{vis} {name} : ¬ Wins .black (toBoard {fb} {fw}) .white := by")
    out.append(f"  apply step_sound lineMasks8Lit_eq (d := {w}) rfl (of_decide_eq_true rfl) rfl rfl")
    for vid, (d, ps) in enumerate(covers):
        pm = pair_mask(ps)
        wit = make_wit(fw2 | (1 << d), ps)
        ps_lit = "[" + ",".join(f"({u},{v})" for u, v in ps) + "]"
        w_lit = "[" + ",".join(str(x) for x in wit) + "]"
        out.append(f"  have vc{vid} : ValidCover {fb} ({fw2} ||| bit {d}) {pm} := validCover_of_checkLeaf lineMasks8Lit_eq rfl (ps := {ps_lit}) (wit := {w_lit}) rfl")
    out.append("  intro m hm hfree")
    out.append("  match m, hm with")
    rep_map = {b: (vid, sub) for b, vid, sub in reps}
    for b in range(64):
        if b in rep_map:
            vid, sub = rep_map[b]
            if vid >= 0:
                out.append(f"  | {b}, _ => exact stepPair_of_validCover (of_decide_eq_true rfl) rfl rfl (of_decide_eq_true rfl) rfl vc{vid}")
            elif sub[0] == "P":
                _, sw, sps = sub
                wit = make_wit(fw2 | (1 << sw), sps)
                ps_lit = "[" + ",".join(f"({u},{v})" for u, v in sps) + "]"
                w_lit = "[" + ",".join(str(x) for x in wit) + "]"
                out.append(f"  | {b}, _ => exact stepPair_sound lineMasks8Lit_eq (d := {sw}) rfl (of_decide_eq_true rfl) rfl rfl (ps := {ps_lit}) (wit := {w_lit}) rfl")
            else:
                out.append(f"  | {b}, _ => exact {child_names[b]}")
        else:
            out.append(f"  | {b}, _ => cases hfree")
    out.append("  | m + 64, hm => omega\n")

def generate_rep(path, shards=16, tag_override=None):
    r0, c0, w1, states = parse_cert(path)
    tag = tag_override if tag_override else f"{r0}{c0}"
    rep_dir = os.path.join(LEAN_ROOT, f"W{tag}")
    if os.path.isdir(rep_dir):
        shutil.rmtree(rep_dir)
    os.makedirs(rep_dir, exist_ok=True)
    keys = sorted(states.keys())
    diag_sym = (r0 == c0)

    # Compress EVERY r2 state with greedy ValidCover set-cover!
    tot_before = sum(count_checks(states[k]) for k in keys)
    states = {k: compress_node(states[k]) for k in keys}
    tot_after = sum(count_checks(states[k]) for k in keys)
    print(f"W{tag}: post-pass ValidCover set-cover compressed checkLeaf {tot_before} -> {tot_after} ({tot_before/max(1,tot_after):.2f}x!)")

    key_to_lem = {}
    shard_items = [[] for _ in range(shards)]
    for idx, k in enumerate(keys):
        sh = idx % shards
        lnm = f"s_{idx}"
        key_to_lem[k] = (sh, lnm)
        shard_items[sh].append((lnm, k[0], k[1], states[k]))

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
            emit_node_lemma(lnm, fw, fb, node, out, lc, depth=0)
        out.append(f"end Wuziqi.EightByEightPure.W{tag}.S{sh}")
        with open(os.path.join(rep_dir, f"S{sh}.lean"), "w") as f:
            f.write("\n".join(out) + "\n")
    print(f"W{tag}: wrote {shards} BitCert8Cover shards ({len(keys)} r2 lemmas)")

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
        "  intro b1 hb1 hfree1",
        "  match b1, hb1 with",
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
                assert diag_sym and w2 == 4*8+4, f"missing {(fw2, fb2)}"
                dfw, dfb = canon_diag(fw2), canon_diag(fb2)
                sh, lnm = key_to_lem[(dfw, dfb)]
                top.append(f"    | {b2}, _ => exact not_wins_transpose_iff (opp' := {dfb}) (defn' := {dfw}) (by decide) (by decide) S{sh}.{lnm}")
        top.append("    | b2 + 64, hb2 => omega")
    top += ["  | b1 + 64, hb1 => omega", "", f"end Wuziqi.EightByEightPure.W{tag}"]
    with open(os.path.join(LEAN_ROOT, f"W{tag}.lean"), "w") as f:
        f.write("\n".join(top) + "\n")
    print(f"W{tag}: wrote aggregator W{tag}.lean")

if __name__ == "__main__":
    generate_rep(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 16, sys.argv[3] if len(sys.argv) > 3 else None)
