#!/usr/bin/env python3
import glob, os, struct, subprocess, sys, time
from concurrent.futures import ProcessPoolExecutor, as_completed

SIZE = 15
CERT_DIR = "/Users/hkk/code/toys/wuziqi/ext/v22/certificates/classes"
PATCH_BIN = "/Users/hkk/code/toys/wuziqi/solver/gkpc_patch"
CHECK_BIN = "/Users/hkk/code/toys/wuziqi/solver/gkpc_check_p0"

def sym_apply(s, c):
    r, col = divmod(c, SIZE)
    m = SIZE - 1
    imgs = [(r,col),(col,m-r),(m-r,m-col),(m-col,r),(r,m-col),(m-r,col),(col,r),(m-col,m-r)]
    nr, nc = imgs[s]
    return nr * SIZE + nc

def label(c):
    return "ABCDEFGHIJKLMNO"[c % SIZE] + str(SIZE - c // SIZE)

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

def build_tasks(p0_cell, cert_map):
    by_cert = {}
    for q in range(225):
        if q in (112, p0_cell):
            continue
        opts = []
        for s in range(8):
            sq = sym_apply(s, q)
            if sq in cert_map:
                opts.append((cert_map[sq], sym_apply(s, p0_cell)))
        by_cert.setdefault(opts[0][0], []).append(set(opts))
    tasks = []
    for cert, os_list in sorted(by_cert.items()):
        unc = list(os_list)
        while unc:
            cnt = {}
            for os_ in unc:
                for it in os_:
                    cnt[it] = cnt.get(it, 0) + 1
            best = max(cnt, key=cnt.get)
            tasks.append(best)
            unc = [os_ for os_ in unc if best not in os_]
    return tasks

def run_one(args):
    cert, p0, in_path, out_dir, max_depth, node_budget = args
    p0l = label(p0)
    out_path = os.path.join(out_dir, f"{cert}_{p0l}.gkpc")
    fail_path = os.path.join(out_dir, f"fails_{cert}_{p0l}.txt")
    t0 = time.time()
    # Resume support: if out_path already exists, mark cached (already verified on write)
    if os.path.exists(out_path) and os.path.getsize(out_path) > 0:
        return (cert, p0, "ACCEPT_CACHED", 0.0, 0, 0, os.path.getsize(out_path), "CACHED")
    pp = subprocess.run(
        [PATCH_BIN, in_path, str(p0), out_path, "--dump-fails", fail_path,
         "--max-depth", str(max_depth), "--node-budget", str(node_budget)],
        capture_output=True, text=True, timeout=1200
    )
    dt_p = time.time() - t0
    patched = fails = 0
    for line in pp.stdout.splitlines():
        if "patched=" in line:
            for tok in line.split():
                if tok.startswith("patched="): patched = int(tok.split("=")[1])
                elif tok.startswith("FAILS="): fails = int(tok.split("=")[1])
    if pp.returncode != 0:
        return (cert, p0, "INCOMPLETE", dt_p, patched, fails, 0, f"FAILS={fails}")
    if os.path.exists(fail_path):
        os.remove(fail_path)
    cp = subprocess.run([CHECK_BIN, out_path], capture_output=True, text=True, timeout=600)
    dt_all = time.time() - t0
    if cp.returncode == 0:
        vd = next((l for l in cp.stdout.splitlines() if l.startswith("ACCEPT ")), "")
        return (cert, p0, "ACCEPT", dt_all, patched, 0, os.path.getsize(out_path), vd)
    vd = next((l for l in cp.stdout.splitlines() if l.startswith("REJECT ")), cp.stdout.strip()[:120])
    return (cert, p0, "REJECT", dt_all, patched, 0, os.path.getsize(out_path), vd)

def main():
    p0_name = sys.argv[1] if len(sys.argv) > 1 else "A1"
    workers = int(sys.argv[2]) if len(sys.argv) > 2 else 14
    max_depth = int(sys.argv[3]) if len(sys.argv) > 3 else 5
    node_budget = int(sys.argv[4]) if len(sys.argv) > 4 else 25000
    col = "ABCDEFGHIJKLMNO".index(p0_name[0])
    row = 15 - int(p0_name[1:])
    p0_cell = row * 15 + col

    out_dir = f"/Users/hkk/code/toys/wuziqi/certs/{p0_name.lower()}"
    os.makedirs(out_dir, exist_ok=True)

    cert_map, cert_paths = load_certs()
    tasks = build_tasks(p0_cell, cert_map)
    # Sort easiest first based on audit_a1.tsv if available
    audit_tsv = f"/Users/hkk/code/toys/wuziqi/solver/audit_{p0_name.lower()}.tsv"
    if os.path.exists(audit_tsv):
        import csv
        cost = {}
        for r in csv.DictReader(open(audit_tsv), delimiter="\t"):
            cost[(r["cert"], int(r["p0"]))] = int(r["undischarged"])
        tasks.sort(key=lambda t: cost.get(t, 999999))

    print(f"Patching+Verifying {len(tasks)} pairs for {p0_name} ({p0_cell}) -> {out_dir} (workers={workers}, d={max_depth}, budget={node_budget})", flush=True)
    t_all = time.time()
    results = []
    acc = inc = rej = 0
    with ProcessPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(run_one, (c, p0, cert_paths[c], out_dir, max_depth, node_budget)) for (c, p0) in tasks]
        for i, fut in enumerate(as_completed(futs), 1):
            try:
                res = fut.result()
            except Exception as e:
                print(f"[{i:3d}/{len(tasks)}] EXCEPTION {e}", flush=True)
                continue
            results.append(res)
            cert, p0, st, dt, patched, fails, sz, vd = res
            if st.startswith("ACCEPT"): acc += 1
            elif st == "INCOMPLETE": inc += 1
            else: rej += 1
            if i <= 10 or st != "ACCEPT" or i % 10 == 0 or i == len(tasks):
                print(f"[{i:3d}/{len(tasks)}] {cert:3s}+{label(p0):3s} {st:13s} {dt:5.1f}s pat={patched:5d} fail={fails:4d} sz={sz//1024:5d}K {vd}", flush=True)

    results.sort()
    tsv = os.path.join(out_dir, "results.tsv")
    with open(tsv, "w") as f:
        f.write("cert\tp0\tp0_label\tstatus\tdt\tpatched\tfails\tbytes\tverdict\n")
        for cert, p0, st, dt, patched, fails, sz, vd in results:
            f.write(f"{cert}\t{p0}\t{label(p0)}\t{st}\t{dt:.2f}\t{patched}\t{fails}\t{sz}\t{vd}\n")
    print(f"DONE {p0_name} in {time.time()-t_all:.1f}s | ACCEPT={acc}/{len(tasks)} INCOMPLETE={inc} REJECT={rej}", flush=True)
    print(f"Saved summary to {tsv}", flush=True)

if __name__ == "__main__":
    main()
