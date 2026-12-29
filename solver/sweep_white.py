#!/usr/bin/env python3
"""Fast deterministic WhiteWin 15 p0 patch + C/Rust dual-verification pipeline.
Uses gkpc_patch --fast-skip (5x+ faster!), verifies with independent Rust checker first
(2.3x faster than C!), falls back to full gkpc_patch (without --fast-skip) if Rust ever
catches a skipped future-stone collision, then cross-verifies with strict C checker!
Saves SHA-256 manifest.json when all 223 Black 3rd moves are covered.
"""
import glob, hashlib, json, os, struct, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, as_completed

SIZE = 15
H8 = 112
CERT_DIR = "/Users/hkk/code/toys/wuziqi/ext/v22/certificates/classes"
PATCH_BIN = "/Users/hkk/code/toys/wuziqi/solver/gkpc_patch_v8"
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
    cert_map = {}
    cert_paths = {}
    for p in sorted(glob.glob(os.path.join(CERT_DIR, "*.gkpc"))):
        name = os.path.basename(p)[:-5]
        with open(p, "rb") as f:
            raw = f.read(32)
            magic, ver, sz, rule, vcf, nc, rid, rsym, nb = struct.unpack("<4sBBBBIIBB", raw[:18])
            nw = raw[18+nb]
            ws = list(raw[18+nb+1:18+nb+1+nw])
            cert_map[ws[0]] = name
            cert_paths[name] = p
    return cert_map, cert_paths

def build_tasks_deterministic(p0_cell, cert_map):
    by_cert = {}
    for q in range(225):
        if q in (H8, p0_cell):
            continue
        opts = sorted(set((cert_map[sym_apply(s, q)], sym_apply(s, p0_cell))
                          for s in range(8) if sym_apply(s, q) in cert_map))
        by_cert.setdefault(opts[0][0], []).append(set(opts))
    tasks = []
    for cert, os_list in sorted(by_cert.items()):
        unc = list(os_list)
        while unc:
            cnt = {}
            for os_ in unc:
                for it in os_:
                    cnt[it] = cnt.get(it, 0) + 1
            best = max(sorted(cnt.keys()), key=lambda k: cnt[k])
            tasks.append(best)
            unc = [os_ for os_ in unc if best not in os_]
    return sorted(tasks)

def run_one(args):
    cert, p0, in_path, out_dir, max_depth, node_budget, dual_c = args
    p0l = label(p0)
    out_path = os.path.join(out_dir, f"{cert}_{p0l}.gkpc")
    fail_path = os.path.join(out_dir, f"fails_{cert}_{p0l}.txt")
    t0 = time.time()
    # Resume support
    if os.path.exists(out_path) and os.path.getsize(out_path) > 100000:
        rp = subprocess.run([RUST_BIN, out_path], capture_output=True, text=True)
        if rp.returncode == 0:
            acc = next((l for l in rp.stdout.splitlines() if l.startswith("ACCEPT ")), "")
            sha = next((l.split()[1] for l in rp.stdout.splitlines() if l.startswith("sha256 ")), "")
            return (cert, p0, "CACHED_OK", time.time()-t0, 0, 0, os.path.getsize(out_path), acc, sha)

    # Direct quiet + exact INFLUENCE fast-skip + 150ms cap (verified 5/5 ACCEPT_DUAL on A8!)
    direct_quiet = ("--direct-quiet" in sys.argv)
    def attempt(fast, quiet=False, budget=None, pms=150):
        b = node_budget if budget is None else budget
        cmd = [PATCH_BIN, in_path, str(p0), out_path, "--dump-fails", fail_path,
               "--max-depth", str(max_depth), "--node-budget", str(b),
               "--max-rounds", "8", "--quiet-ms", "5000"]
        if pms > 0:
            cmd += ["--patch-ms", str(pms)]
        if fast:
            cmd.append("--fast-skip")
        if not quiet:
            cmd.append("--no-quiet")
        return subprocess.run(cmd, capture_output=True, text=True, timeout=900)

    if direct_quiet:
        pp = attempt(True, True, node_budget, 150)
    else:
        pp = attempt(True, False, node_budget, 80)
        if pp.returncode != 0:
            fails = 9999
            for line in pp.stdout.splitlines():
                if "FAILS=" in line:
                    for tok in line.split():
                        if tok.startswith("FAILS="): fails = int(tok.split("=")[1])
            if fails <= 350:
                pp = attempt(True, True, max(node_budget, 40000), 400)
    used_fast = True
    if pp.returncode != 0:
        # Don't waste time retrying without fast-skip on solver INCOMPLETE; only retry on Rust REJECT
        patched = fails = 0
        for line in pp.stdout.splitlines():
            if "patched=" in line:
                for tok in line.split():
                    if tok.startswith("patched="): patched = int(tok.split("=")[1])
                    elif tok.startswith("FAILS="): fails = int(tok.split("=")[1])
        return (cert, p0, "INCOMPLETE", time.time()-t0, patched, fails, 0, f"FAILS={fails}", "")

    rp = subprocess.run([RUST_BIN, out_path], capture_output=True, text=True, timeout=600)
    if rp.returncode != 0:
        # Fast-skip skipped a rare future-stone collision -> rerun exact!
        used_fast = False
        pp = attempt(False, True, max(node_budget, 40000), 500)
        if pp.returncode != 0:
            return (cert, p0, "INCOMPLETE_EXACT", time.time()-t0, 0, -1, 0, "exact failed", "")
        rp = subprocess.run([RUST_BIN, out_path], capture_output=True, text=True, timeout=600)
        if rp.returncode != 0:
            vd = next((l for l in rp.stdout.splitlines() if l.startswith("REJECT ")), "ERR")
            return (cert, p0, "RUST_REJECT", time.time()-t0, 0, 0, 0, vd, "")

    acc = next((l for l in rp.stdout.splitlines() if l.startswith("ACCEPT ")), "")
    sha = next((l.split()[1] for l in rp.stdout.splitlines() if l.startswith("sha256 ")), "")

    if dual_c:
        cp = subprocess.run([C_BIN, out_path], capture_output=True, text=True, timeout=600)
        c_acc = next((l for l in cp.stdout.splitlines() if l.startswith("ACCEPT ") or l.startswith("REJECT ")), "ERR")
        if cp.returncode != 0 or c_acc != acc:
            return (cert, p0, "C_MISMATCH", time.time()-t0, 0, 0, os.path.getsize(out_path), f"R:{acc} C:{c_acc}", sha)

    if os.path.exists(fail_path):
        os.remove(fail_path)
    patched = 0
    for line in pp.stdout.splitlines():
        if "patched=" in line:
            for tok in line.split():
                if tok.startswith("patched="): patched = int(tok.split("=")[1])
    tag = "ACCEPT_FAST" if used_fast else "ACCEPT_EXACT"
    return (cert, p0, tag, time.time()-t0, patched, 0, os.path.getsize(out_path), acc, sha)

def main():
    p0_name = sys.argv[1]
    workers = int(sys.argv[2]) if len(sys.argv) > 2 else 14
    max_depth = int(sys.argv[3]) if len(sys.argv) > 3 else 5
    node_budget = int(sys.argv[4]) if len(sys.argv) > 4 else 40000
    dual_c = ("--no-c" not in sys.argv)
    p0_cell = cell_of(p0_name)
    out_dir = f"/Users/hkk/code/toys/wuziqi/certs/{p0_name.lower()}"
    os.makedirs(out_dir, exist_ok=True)

    cert_map, cert_paths = load_certs()
    tasks = build_tasks_deterministic(p0_cell, cert_map)
    # Process easiest certs first (O15..I10 before H9..H15!)
    tasks.sort(key=lambda t: (-ord(t[0][0]), -int(t[0][1:]), t[1]))
    print(f"SWEEP {p0_name} ({p0_cell}): {len(tasks)} pairs | workers={workers} d={max_depth} budget={node_budget} dual_c={dual_c}", flush=True)
    t_all = time.time()
    results = []
    okc = incc = rejc = 0
    with ThreadPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(run_one, (c, p0, cert_paths[c], out_dir, max_depth, node_budget, dual_c)) for (c, p0) in tasks]
        for i, fut in enumerate(as_completed(futs), 1):
            try:
                res = fut.result()
            except Exception as e:
                print(f"[{i:3d}/{len(tasks)}] EXC {e}", flush=True)
                incc += 1
                continue
            results.append(res)
            cert, p0, st, dt, pat, fl, sz, vd, sha = res
            if st.startswith("ACCEPT") or st == "CACHED_OK": okc += 1
            elif st.startswith("INCOMPLETE"): incc += 1
            else: rejc += 1
            if i <= 6 or i % 25 == 0 or i == len(tasks) or (not st.startswith("ACCEPT") and st != "CACHED_OK"):
                print(f"[{i:3d}/{len(tasks)}] {cert:3s}+{label(p0):3s} {st:12s} {dt:5.1f}s pat={pat:5d} fl={fl:4d} sz={sz//1024:5d}K {vd}", flush=True)

    results.sort()
    tsv = os.path.join(out_dir, "results.tsv")
    with open(tsv, "w") as f:
        f.write("cert\tp0\tp0_label\tstatus\tdt\tpatched\tfails\tbytes\tverdict\tsha256\n")
        for cert, p0, st, dt, pat, fl, sz, vd, sha in results:
            f.write(f"{cert}\t{p0}\t{label(p0)}\t{st}\t{dt:.2f}\t{pat}\t{fl}\t{sz}\t{vd}\t{sha}\n")
    dt_tot = time.time() - t_all
    print(f"DONE {p0_name} in {dt_tot:.1f}s | ACCEPT={okc}/{len(tasks)} INCOMPLETE={incc} REJECT={rejc}", flush=True)
    if okc == len(tasks):
        files = {f"{c}_{label(p0)}.gkpc": {"sha256": sha, "bytes": sz, "bound": int(vd.split("=")[1])}
                 for c, p0, st, dt, pat, fl, sz, vd, sha in results}
        manifest = {"p0": p0_name, "p0_cell": p0_cell, "cover_size": len(files), "total_q": 223, "files": files}
        json.dump(manifest, open(os.path.join(out_dir, "manifest.json"), "w"), indent=2)
        print(f"WROTE {out_dir}/manifest.json (COMPLETE!)", flush=True)

if __name__ == "__main__":
    main()
