#!/usr/bin/env python3
"""Rapfi NNUE (Freestyle, rule 0) probe across the 15x15 transition zone
and selected stubborn residual positions.

NOTE: Rapfi evaluations are search heuristics for scientific triage ONLY,
NOT formal mathematical proofs.
"""
import os, re, subprocess, sys, time

RAPFI_DIR = "/Users/hkk/code/toys/wuziqi/ext/rapfi/Rapfi/build/arm64-clang-Native"
RAPFI_BIN = os.path.join(RAPFI_DIR, "pbrain-rapfi")

COLS = "ABCDEFGHIJKLMNO"

def to_xy(label):
    c = COLS.index(label[0])
    r = 15 - int(label[1:])
    return (c, r)

def to_label(x, y):
    return f"{COLS[x]}{15 - y}"

def start_engine(threads=4, hash_kb=262144):
    p = subprocess.Popen(
        [RAPFI_BIN],
        cwd=RAPFI_DIR,
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        bufsize=1,
    )
    def send(cmd):
        p.stdin.write(cmd + "\n")
        p.stdin.flush()
    def read_until(pred):
        lines = []
        while True:
            line = p.stdout.readline()
            if not line:
                break
            line = line.strip()
            lines.append(line)
            if pred(line):
                break
        return lines
    send("START 15")
    read_until(lambda l: l == "OK" or l.startswith("ERROR"))
    send("INFO RULE 0")
    send(f"INFO THREAD_NUM {threads}")
    send(f"INFO HASH_SIZE {hash_kb}")
    send("INFO SEARCH_TYPE alphabeta")
    send("INFO SHOW_DETAIL 2")
    send("INFO USEDATABASE 0")
    return p, send, read_until

def analyze_pos(send, read_until, black_stones, white_stones, side_to_move, timeout_ms=6000, nbest=3):
    """side_to_move: 'B' or 'W'. Returns dict with best_move, eval (from side_to_move POV), depth, pv, nbest_lines."""
    send("YXHASHCLEAR")
    send(f"INFO TIMEOUT_TURN {timeout_ms}")
    send(f"INFO TIME_LEFT {timeout_ms * 10}")
    send("YXBOARD")
    # Rapfi treats first non-wall entry as Black; interleave B, W in valid order
    # Color field: 1 = side_to_move (engine), 2 = opponent
    eng_is_b = (side_to_move == "B")
    nb, nw = len(black_stones), len(white_stones)
    i = j = 0
    # Strict alternating order starting with B (Wait: if nw > nb, start with W? Protocol says first non-wall is Black!
    # Check: for WhiteWin color-swapped positions, nb+1=nw -> swap B<->W labels so engine plays Black with fewer stones!)
    bs = list(black_stones)
    ws = list(white_stones)
    if nw > nb:
        # Swap colors conceptually so first entry is the majority color (Black in Rapfi's parser)!
        bs, ws = ws, bs
        eng_is_b = not eng_is_b
    turn_b = True
    while i < len(bs) or j < len(ws):
        if turn_b and i < len(bs):
            x, y = to_xy(bs[i]); i += 1
            col = 1 if eng_is_b else 2
            send(f"{x},{y},{col}")
        elif not turn_b and j < len(ws):
            x, y = to_xy(ws[j]); j += 1
            col = 2 if eng_is_b else 1
            send(f"{x},{y},{col}")
        elif i < len(bs):
            x, y = to_xy(bs[i]); i += 1
            col = 1 if eng_is_b else 2
            send(f"{x},{y},{col}")
        else:
            x, y = to_xy(ws[j]); j += 1
            col = 2 if eng_is_b else 1
            send(f"{x},{y},{col}")
        turn_b = not turn_b
    send("DONE")
    send(f"YXNBEST {max(1, nbest)}")
    lines = read_until(lambda l: re.match(r"^\d+,\d+$", l) is not None or l.startswith("ERROR"))
    move_line = lines[-1] if lines else "ERR"
    # Parse last INFO / MESSAGE (k) lines
    last_ev = None
    last_wr = None
    last_depth = None
    last_pv = ""
    last_nodes = None
    nbest_lines = {}
    cur_pv = None
    for l in lines:
        if l.startswith("INFO PV "):
            tok = l.split()[2]
            cur_pv = int(tok) if tok.isdigit() else None
        elif l.startswith("INFO EVAL "):
            last_ev = l.split()[2]
        elif l.startswith("INFO WINRATE "):
            last_wr = l.split()[2]
        elif l.startswith("INFO DEPTH "):
            last_depth = l.split()[2]
        elif l.startswith("INFO TOTALNODES "):
            last_nodes = l.split()[2]
        elif l.startswith("MESSAGE ("):
            m = re.match(r"MESSAGE \((\d+)\)\s+([+-]?\S+)\s+\|\s+([\d-]+)\s+\|\s+(.*)$", l)
            if m:
                nbest_lines[int(m.group(1))] = (m.group(2), m.group(3), m.group(4))
        elif l.startswith("MESSAGE Depth "):
            m = re.match(r"MESSAGE Depth\s+([\d-]+)\s+\|\s+Eval\s+([+-]?\S+)\s+\|\s+Time\s+\S+\s+\|\s+(.*)$", l)
            if m:
                last_depth, last_ev, last_pv = m.group(1), m.group(2), m.group(3)
    # Format move
    mv = move_line
    if re.match(r"^\d+,\d+$", move_line):
        x, y = map(int, move_line.split(","))
        mv = to_label(x, y)
    if 1 in nbest_lines:
        last_ev, last_depth, last_pv = nbest_lines[1]
    tail = [f"  ({k}) ev={v[0]:>7s} d={v[1]:>5s} pv={v[2]}" for k, v in sorted(nbest_lines.items())]
    return {"move": mv, "ev": last_ev, "wr": last_wr, "depth": last_depth, "nodes": last_nodes, "pv": last_pv, "tail": tail}

def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "transition"
    p, send, read_until = start_engine(threads=4, hash_kb=524288)
    try:
        if mode == "sanity":
            r = analyze_pos(send, read_until, ["H8"], [], "W", timeout_ms=3000, nbest=2)
            print("SANITY H8 (W to move):", r["move"], "ev=", r["ev"], "d=", r["depth"], "n=", r["nodes"])
            for l in r["tail"]:
                print(" ", l)
        elif mode == "transition":
            # Calibration anchors + ALL 12 transition-zone points!
            pts = [
                # Anchors (known/near-known)
                ("H8", "ANCHOR_BW_LEAN"),
                ("G8", "ANCHOR_BW_113/119"),
                ("G7", "ANCHOR_BW_112/119"),
                ("C3", "ANCHOR_WW_84/118"),
                ("B2", "ANCHOR_WW_94/118"),
                ("A1", "ANCHOR_WW_123/123"),
                # 12 Transition-zone points (d=2,3,4)
                ("F8", "TRANS_d2"), ("F7", "TRANS_d2"), ("F6", "TRANS_d2"),
                ("E8", "TRANS_d3"), ("E7", "TRANS_d3"), ("E6", "TRANS_d3"), ("E5", "TRANS_d3"),
                ("D8", "TRANS_d4"), ("D7", "TRANS_d4"), ("D6", "TRANS_d4"), ("D5", "TRANS_d4"), ("D4", "TRANS_d4"),
            ]
            t_ms = int(sys.argv[2]) if len(sys.argv) > 2 else 6000
            # Self-verify sign convention first!
            obv_b = analyze_pos(send, read_until, ["H8","I8","J8","K8"], ["A1","A2","A3"], "W", timeout_ms=1000, nbest=1)
            obv_w = analyze_pos(send, read_until, ["A1","A2","A3","B1"], ["H8","I8","J8","K8"], "W", timeout_ms=1000, nbest=1)
            print(f"SIGN_CHECK OBV_B_4INROW(W): mv={obv_b['move']} ev={obv_b['ev']} wr={obv_b['wr']} (expect -M2, wr=0)", flush=True)
            print(f"SIGN_CHECK OBV_W_4INROW(W): mv={obv_w['move']} ev={obv_w['ev']} wr={obv_w['wr']} (expect +M1, wr=1)", flush=True)
            print(f"=== RAPFI TRANSITION-ZONE PROBE (timeout={t_ms}ms/pos, RULE=0 Freestyle, YXNBEST 1) ===", flush=True)
            print(f"{'POS':3s} {'TAG':18s} | {'2.W':3s} {'W_EV':>7s} {'W_WR':>6s} {'DEPTH':>7s} {'NODES':>6s} | {'PV'}", flush=True)
            print("-" * 104, flush=True)
            for pos, tag in pts:
                # 1.B pos, 2.W to move (best White reply + eval/winrate from White POV)
                r = analyze_pos(send, read_until, [pos], [], "W", timeout_ms=t_ms, nbest=1)
                print(f"{pos:3s} {tag:18s} | {r['move']:3s} {str(r['ev']):>7s} {str(r['wr']):>6s} {str(r['depth']):>7s} {str(r['nodes']):>6s} | {r['pv'][:40]}", flush=True)
        elif mode == "stubborn":
            cases = [
                ("G7_H10_G7_G9 (B 3rd)", ["G7"], ["G9"], "B", 6),
                ("G8_I9_G8_H9 (B 3rd)",  ["G8"], ["H9"], "B", 6),
                ("G7_H9_G7_G8 (B 3rd)",  ["G7"], ["G8"], "B", 6),
                ("G7_I9_G7_H8 (B 3rd)",  ["G7"], ["H8"], "B", 6),
                ("A8_J11_H15_fail1 (B)", ["J12","I9","G8","H8","J8","I7"], ["H15","J13","K12","J11","I10","J10","H9"], "B", 5),
                ("A8_J11_H15_fail2 (B)", ["J12","I9","G8","H8","J8","I7"], ["H15","J13","J11","I10","J10","H9","I8"], "B", 5),
                ("B2_J10_N14_fail1 (B)", ["G9","I9","H8"], ["N14","M13","K11","J10"], "B", 5),
            ]
            for name, bs, ws, stm, nb in cases:
                r = analyze_pos(send, read_until, bs, ws, stm, timeout_ms=8000, nbest=nb)
                print(f"\n=== {name} -> best={r['move']} ev={r['ev']} d={r['depth']} n={r['nodes']} ===", flush=True)
                for l in r["tail"]:
                    print(" ", l, flush=True)
    finally:
        try:
            send("END")
        except Exception:
            pass
        p.terminate()

if __name__ == "__main__":
    main()
