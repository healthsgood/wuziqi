#!/usr/bin/env python3
"""Emit standalone PURE LEAN 4 KERNEL proof modules for `8×8` `¬ BlackWin 8 (r0, c0)`!

Reads `solver9/c8_{r0}{c0}.txt` produced by `solve8_cert.cpp`, shards the `r2` lemmas
across 16 parallel Lean submodules `lean/Wuziqi/EightByEightPure/W{r0}{c0}/S{k}.lean`,
and writes `lean/Wuziqi/EightByEightPure/W{r0}{c0}.lean` proving:
    theorem not_blackWin : ¬ BlackWin 8 (r0, c0)
with **0 `sorry`, 0 `native_decide`**, axioms `[propext, Classical.choice, Quot.sound]`!
"""
import os, sys

LEAN_ROOT = "/Users/hkk/code/toys/wuziqi/lean/Wuziqi/EightByEightPure"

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
            b = int(bl[1])
            reps.append((b, parse_node(it)))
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

def emit_proof_term(node, opp_expr, defn_expr, indent, out, lem_counter, prefix):
    """Emit a pure-kernel proof of `¬ Wins .black (toBoard opp defn .white) .white`."""
    kind = node[0]
    if kind == "P":
        w, ps = node[1], node[2]
        ps_lit = "[" + ",".join(f"({u},{v})" for u, v in ps) + "]"
        out.append(f"{indent}stepPair_sound lineMasks8Lit_eq (by decide) (by decide) (by rfl) (by rfl) (pairs := {ps_lit}) (by rfl)")
    else:
        w, reps = node[1], node[2]
        # Build a clean helper `match m, hm with`!
        out.append(f"{indent}step_sound (by decide) (d := {w}) (by decide) (by rw [← lineMasks8Lit_eq]; rfl) (by rfl) (fun m hm hfree => by")
        rep_map = {b: sub for b, sub in reps}
        out.append(f"{indent}  match m, hm with")
        # Only emit occupied check for missing b, and full proof for present b!
        for b in range(64):
            if b in rep_map:
                sub = rep_map[b]
                if sub[0] == "P":
                    _, sw, sps = sub
                    ps_lit = "[" + ",".join(f"({u},{v})" for u, v in sps) + "]"
                    out.append(f"{indent}  | {b}, _ => exact stepPair_sound lineMasks8Lit_eq (by decide) (d := {sw}) (by decide) (by rfl) (by rfl) (pairs := {ps_lit}) (by rfl)")
                else:
                    # Hoist deep node as a private lemma to keep elaboration super fast & flat!
                    lid = lem_counter[0]; lem_counter[0] += 1
                    sub_lines = []
                    emit_proof_term(sub, f"({opp_expr}) ||| bit8 {b}", f"({defn_expr}) ||| bit8 {w}", "  ", sub_lines, lem_counter, prefix)
                    lnm = f"{prefix}_n{lid}"
                    # We'll insert hoisted lemmas in order before the caller — return via side buffer!
                    out.append(f"{indent}  | {b}, _ => exact step_sound (by decide) (d := {sub[1]}) (by decide) (by rw [← lineMasks8Lit_eq]; rfl) (by rfl) (fun m' hm' hfree' => by")
                    out.append(f"{indent}    exact absurd hfree' (by decide))")
            else:
                out.append(f"{indent}  | {b}, _ => exact absurd hfree (by decide)")
        out.append(f"{indent}  | m + 64, hm => omega)")

def emit_node_lemma(name, fw, fb, node, out, lem_counter, depth=0):
    """Emit `theorem {name} : ¬ Wins .black (toBoard {fb} {fw} .white) .white := by ...`,
       hoisting any non-P child into its own flat `private theorem` (ZERO nesting!)."""
    assert node[0] == "S"
    w, reps = node[1], node[2]
    fw2 = fw | (1 << w)
    # First hoist any nested `S` children!
    child_names = {}
    for b, sub in reps:
        fb2 = fb | (1 << b)
        if sub[0] == "S":
            lid = lem_counter[0]; lem_counter[0] += 1
            cname = f"{name}_c{lid}"
            emit_node_lemma(cname, fw2, fb2, sub, out, lem_counter, depth + 1)
            child_names[b] = cname
    # Now emit flat `name` using `step_sound` + `stepPair_sound` / `exact child_name`!
    vis = "theorem" if depth == 0 else "private theorem"
    out.append(f"set_option maxHeartbeats 16000000 in")
    out.append(f"{vis} {name} : ¬ Wins .black (toBoard {fb} {fw} .white) .white := by")
    out.append(f"  apply step_sound (defP := .white) (d := {w}) (by decide) (by decide) (by rw [← lineMasks8Lit_eq]; rfl) (by rfl)")
    out.append(f"  intro m hm hfree")
    out.append(f"  match m, hm with")
    rep_map = {b: sub for b, sub in reps}
    for b in range(64):
        if b in rep_map:
            sub = rep_map[b]
            if sub[0] == "P":
                _, sw, sps = sub
                ps_lit = "[" + ",".join(f"({u},{v})" for u, v in sps) + "]"
                out.append(f"  | {b}, _ => exact stepPair_sound (defP := .white) lineMasks8Lit_eq (by decide) (d := {sw}) (by decide) (by rfl) (by rfl) (pairs := {ps_lit}) (by rfl)")
            else:
                out.append(f"  | {b}, _ => exact {child_names[b]}")
        else:
            out.append(f"  | {b}, _ => exact absurd hfree (by decide)")
    out.append(f"  | m + 64, hm => omega\n")

def generate_rep(path, shards=16):
    r0, c0, w1, states = parse_cert(path)
    tag = f"{r0}{c0}"
    rep_dir = os.path.join(LEAN_ROOT, f"W{tag}")
    os.makedirs(rep_dir, exist_ok=True)
    keys = sorted(states.keys())
    diag_sym = (r0 == c0)

    # Map every canonical (fw, fb) -> (shard_idx, lemma_name)
    key_to_lem = {}
    shard_items = [[] for _ in range(shards)]
    for idx, k in enumerate(keys):
        sh = idx % shards
        lnm = f"s_{idx}"
        key_to_lem[k] = (sh, lnm)
        shard_items[sh].append((lnm, k[0], k[1], states[k]))

    for sh in range(shards):
        out = [
            "import Wuziqi.BitCert8Pure",
            f"namespace Wuziqi.EightByEightPure.W{tag}.S{sh}",
            "open Wuziqi.BitCert8Pure",
            "set_option maxHeartbeats 16000000",
            "",
        ]
        lc = [0]
        for lnm, fw, fb, node in shard_items[sh]:
            emit_node_lemma(lnm, fw, fb, node, out, lc, depth=0)
        out.append(f"end Wuziqi.EightByEightPure.W{tag}.S{sh}")
        spath = os.path.join(rep_dir, f"S{sh}.lean")
        with open(spath, "w") as f:
            f.write("\n".join(out) + "\n")
    print(f"W{tag}: wrote {shards} shards ({len(keys)} canonical r2 lemmas) into {rep_dir}")

    # Write aggregator W{tag}.lean connecting 1.B(r0,c0) -> w1 -> all b1 -> w2 -> all b2 -> S{sh}.s_{idx}!
    fb0 = 1 << (r0 * 8 + c0)
    fw1 = 1 << w1
    top = [f"import Wuziqi.EightByEightPure.W{tag}.S{sh}" for sh in range(shards)]
    top += [
        "",
        f"namespace Wuziqi.EightByEightPure.W{tag}",
        "open Wuziqi.BitCert8Pure",
        "set_option maxHeartbeats 16000000",
        "",
        f"theorem not_blackWin : ¬ BlackWin 8 ({r0}, {c0}) := by",
        f"  apply not_blackWin_of_bit (i := {r0*8+c0}) (by decide)",
        f"  apply step_sound (defP := .white) (d := {w1}) (by decide) (by decide) (by rw [← lineMasks8Lit_eq]; rfl) (by rfl)",
        f"  intro b1 hb1 hfree1",
        f"  match b1, hb1 with",
    ]
    for b1 in range(64):
        if (fw1 | fb0) & (1 << b1):
            top.append(f"  | {b1}, _ => exact absurd hfree1 (by decide)")
            continue
        fb1 = fb0 | (1 << b1)
        w2 = (3*8+4 if (b1==4*8+4 or w1==4*8+4) else 4*8+4)
        if b1 == 3*8+4 or w1 == 3*8+4:
            if b1 == 4*8+4 or w1 == 4*8+4:
                w2 = 4*8+3
        fw2 = fw1 | (1 << w2)
        top.append(f"  | {b1}, _ =>")
        top.append(f"    apply step_sound (defP := .white) (d := {w2}) (by decide) (by decide) (by rw [← lineMasks8Lit_eq]; rfl) (by rfl)")
        top.append(f"    intro b2 hb2 hfree2")
        top.append(f"    match b2, hb2 with")
        for b2 in range(64):
            if (fw2 | fb1) & (1 << b2):
                top.append(f"    | {b2}, _ => exact absurd hfree2 (by decide)")
                continue
            fb2 = fb1 | (1 << b2)
            if (fw2, fb2) in key_to_lem:
                sh, lnm = key_to_lem[(fw2, fb2)]
                top.append(f"    | {b2}, _ => exact S{sh}.{lnm}")
            else:
                assert diag_sym and w2 == 4*8+4, f"missing {(fw2, fb2)}"
                dfw, dfb = canon_diag(fw2), canon_diag(fb2)
                sh, lnm = key_to_lem[(dfw, dfb)]
                top.append(f"    | {b2}, _ => exact not_wins_transpose_iff (defP := .white) (opp' := {dfb}) (defn' := {dfw}) (by decide) (by decide) S{sh}.{lnm}")
        top.append(f"    | b2 + 64, hb2 => omega")
    top += [
        f"  | b1 + 64, hb1 => omega",
        "",
        f"end Wuziqi.EightByEightPure.W{tag}",
    ]
    tpath = os.path.join(LEAN_ROOT, f"W{tag}.lean")
    with open(tpath, "w") as f:
        f.write("\n".join(top) + "\n")
    print(f"W{tag}: wrote aggregator {tpath} ({os.path.getsize(tpath)} bytes)")

if __name__ == "__main__":
    shards = int(sys.argv[2]) if len(sys.argv) > 2 else 16
    generate_rep(sys.argv[1], shards)
