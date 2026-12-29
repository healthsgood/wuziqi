#!/usr/bin/env python3
"""D4-swapped WhiteWin 15 p0 patcher + C/Rust dual-verification pipeline.

Uses classRootP0_comm: (B={H8}, W={q, p0}) == (B={H8}, W={p0, q}).
For positions whose p0 has a D4 image in ext/v22 (A1=O15, A2=N15, A3=M15,
A4=L15, A5=K15, A6=J15, A7=I15, A8=H15, B2=N14, B8=H14, C3=M13, C8=H13,
D4=L12, D8=H12, E5=K11, E8=H11, F6=J10, F8=H10, G7=I9, G8=H9), patches
<p0'>.gkpc with extra white stone q' — bypassing severe edge/axis collisions
that stall <q'>.gkpc + p0'!

Usage:
  python3 -u sweep_white_swap.py POS WORKERS [--dry-run] [--quiet-first] [--timeout SEC]
"""
import glob, os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, as_completed

SIZE = 15
H8 = 112
CERT_DIR = "/Users/hkk/code/toys/wuziqi/ext/v22/certificates/classes"
PATCH_BIN = "/Users/hkk/code/toys/wuziqi/solver/gkpc_patch_v9"
RUST_BIN = "/Users/hkk/code/toys/wuziqi/solver/checker-rust-p0/target/release/gkpc-check3"
C_BIN = "/Users/hkk/code/toys/wuziqi/solver/gkpc_check_p0"

def sym_apply(s, c):
    r, col = divmod(c, SIZE)
    m = SIZE - 1
    imgs = [(r,col),(col,m-r),(m-r,m-col),(m-col,r),(r,m-col),(m-r,col),(col,r),(m-col,m-r)]
    nr, nc = imgs[s]
    return nr * SIZE + nc

def label(c):
    return "ABCDEFGHIJKLMNO"[c % SIZE] + str(SIZE - c // SIZE)

def cell_of(name):
    return (15 - int(name[1:])) * 15 + "ABCDEFGHIJKLMNO".index(name[0])

def load_certs():
    return set(os.path.basename(p)[:-5] for p in glob.glob(os.path.join(CERT_DIR, "*.gkpc")))

def find_missing_swapped(pos_name, out_dir, certs):
    pc = cell_of(pos_name)
    covered = set()
    if os.path.isdir(out_dir):
        for p in glob.glob(os.path.join(out_dir, "*.gkpc")):
            bn = os.path.basename(p)[:-5]
            parts = bn.split("_")
            if len(parts) != 2:
                continue
            a, b = cell_of(parts[0]), cell_of(parts[1])
            for s in range(8):
                if sym_apply(s, b) == pc:
                    covered.add(sym_apply(s, a))
                if sym_apply(s, a) == pc:
                    covered.add(sym_apply(s, b))
    miss = [q for q in range(225) if q not in (H8, pc) and q not in covered]
    stab = [s for s in range(8) if sym_apply(s, pc) == pc]
    reps = sorted(set(min(sym_apply(s, q) for s in stab) for q in miss))
    tasks = []
    for q in reps:
        swaps = sorted(set(
            (label(sym_apply(s, pc)), sym_apply(s, q))
            for s in range(8)
            if label(sym_apply(s, pc)) in certs
        ))
        if swaps:
            # Prefer the q' farthest from p0' (Chebyshev distance) to minimize collision!
            best = max(swaps, key=lambda kv: (
                max(abs(cell_of(kv[0]) // SIZE - kv[1] // SIZE),
                    abs(cell_of(kv[0]) % SIZE - kv[1] % SIZE)),
                kv[0], -kv[1]
            ))
            tasks.append((q, best[0], best[1]))
    return 223 - len(miss), reps, tasks

def run_one(args):
    q_canon, cert, p0, out_dir, quiet_first, timeout_sec = args
    p0l = label(p0)
    out_path = os.path.join(out_dir, f"{cert}_{p0l}.gkpc")
    fail_path = os.path.join(out_dir, f"fails_{cert}_{p0l}_swap.txt")
    in_path = os.path.join(CERT_DIR, f"{cert}.gkpc")
    t0 = time.time()
    if os.path.exists(out_path) and os.path.getsize(out_path) > 100000:
        return (cert, p0l, "EXISTS", time.time()-t0, "")

    def attempt(fast, quiet, rounds=10, dfpn_n=30000, dfpn_ms=4000, pms=300):
        cmd = [PATCH_BIN, in_path, str(p0), out_path, "--dump-fails", fail_path,
               "--max-depth", "5", "--forced-left", "5", "--node-budget", "100000",
               "--max-rounds", str(rounds), "--quiet-ms", "12000", "--patch-ms", str(pms),
               "--dfpn-nodes", str(dfpn_n), "--dfpn-ms", str(dfpn_ms)]
        if fast:
            cmd.append("--fast-skip")
        if not quiet:
            cmd.append("--no-quiet")
        return subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_sec)

    try:
        if quiet_first:
            pp = attempt(True, True, 10, 30000, 4000, 300)
        else:
            # Fast Pass 1 triage (seconds, not minutes!): --no-quiet --max-rounds 2 --dfpn-nodes 0
            pp = attempt(True, False, 2, 0, 0, 50)
            fails = 9999
            for l in pp.stdout.splitlines():
                if "FAILS=" in l:
                    for tok in l.split():
                        if tok.startswith("FAILS="):
                            fails = int(tok.split("=")[1])
            print(f"  [triage] {cert}+{p0l:<3s} q={label(q_canon):3s} rc={pp.returncode} FAILS={fails} ({time.time()-t0:.1f}s)", flush=True)
            if pp.returncode != 0 and fails <= 80:
                pp = attempt(True, True, 10, 30000, 4000, 300)
    except subprocess.TimeoutExpired:
        return (cert, p0l, "TIMEOUT", time.time()-t0, f"q={label(q_canon)}")

    if pp.returncode != 0:
        lines = [l.strip() for l in pp.stdout.splitlines() if "[repair" in l or "FAILS=" in l]
        return (cert, p0l, "INC", time.time()-t0, f"q={label(q_canon)} | " + " | ".join(lines[-4:]))

    def dual_check():
        rp = subprocess.run([RUST_BIN, out_path], capture_output=True, text=True, timeout=600)
        racc = next((l for l in rp.stdout.splitlines() if l.startswith("ACCEPT") or l.startswith("REJECT")), "ERR")
        if rp.returncode != 0:
            return False, f"R:{racc}"
        cp = subprocess.run([C_BIN, out_path], capture_output=True, text=True, timeout=600)
        cacc = next((l for l in cp.stdout.splitlines() if l.startswith("ACCEPT") or l.startswith("REJECT")), "ERR")
        return (cp.returncode == 0 and racc == cacc), f"R:{racc} C:{cacc}"

    ok, msg = dual_check()
    if not ok and msg.startswith("R:REJECT"):
        # Fast-skip missed a rare future-stone collision -> rerun exact!
        try:
            pp2 = attempt(False, True)
        except subprocess.TimeoutExpired:
            if os.path.exists(out_path):
                os.remove(out_path)
            return (cert, p0l, "TIMEOUT_EXACT", time.time()-t0, f"q={label(q_canon)}")
        if pp2.returncode != 0:
            if os.path.exists(out_path):
                os.remove(out_path)
            return (cert, p0l, "INC_EXACT", time.time()-t0, f"q={label(q_canon)}")
        ok, msg = dual_check()

    if ok:
        if os.path.exists(fail_path):
            os.remove(fail_path)
        return (cert, p0l, "ACCEPT_DUAL", time.time()-t0, f"q={label(q_canon)} {msg}")
    else:
        if os.path.exists(out_path):
            os.remove(out_path)
        return (cert, p0l, "FAIL", time.time()-t0, f"q={label(q_canon)} {msg}")

def main():
    if len(sys.argv) < 3:
        print("usage: sweep_white_swap.py POS WORKERS [--dry-run] [--quiet-first] [--timeout SEC]")
        sys.exit(2)
    pos_name = sys.argv[1].upper()
    workers = int(sys.argv[2])
    dry = "--dry-run" in sys.argv
    quiet_first = "--quiet-first" in sys.argv
    timeout_sec = 900
    if "--timeout" in sys.argv:
        i = sys.argv.index("--timeout")
        timeout_sec = int(sys.argv[i + 1])

    out_dir = f"/Users/hkk/code/toys/wuziqi/certs/{pos_name.lower()}"
    os.makedirs(out_dir, exist_ok=True)
    certs = load_certs()
    cov, reps, tasks = find_missing_swapped(pos_name, out_dir, certs)
    print(f"SWAP_SWEEP {pos_name}: covered={cov}/223 canon_miss={len(reps)} swap_tasks={len(tasks)} workers={workers} quiet_first={quiet_first}", flush=True)
    for q, cert, p0 in tasks:
        print(f"  q={label(q):3s} -> {cert}.gkpc + {label(p0)}", flush=True)
    if dry or not tasks:
        return
    jobs = [(q, cert, p0, out_dir, quiet_first, timeout_sec) for q, cert, p0 in tasks]
    ok_cnt = 0
    with ThreadPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(run_one, j) for j in jobs]
        for idx, fut in enumerate(as_completed(futs), 1):
            cert, p0l, status, dt, msg = fut.result()
            if status == "ACCEPT_DUAL":
                ok_cnt += 1
            print(f"[{idx:2d}/{len(jobs)}] {cert}+{p0l:<3s} {status:13s} {dt:6.1f}s | {msg}", flush=True)
    print(f"DONE {pos_name}: {ok_cnt}/{len(jobs)} ACCEPT_DUAL", flush=True)

if __name__ == "__main__":
    main()
