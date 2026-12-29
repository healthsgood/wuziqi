#!/usr/bin/env python3
import glob, os, struct, subprocess, sys, time
from concurrent.futures import ProcessPoolExecutor, as_completed

SIZE = 15
CERT_DIR = "/Users/hkk/code/toys/wuziqi/ext/v22/certificates/classes"
AUDIT_BIN = "/Users/hkk/code/toys/wuziqi/solver/gkpc_audit"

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
    cert, p0, path = args
    t0 = time.time()
    p = subprocess.run(
        [AUDIT_BIN, path, str(p0)],
        env={**os.environ, "AUDIT": "1"},
        capture_output=True, text=True
    )
    dt = time.time() - t0
    audit_line = ""
    verdict = ""
    replies = ""
    for line in p.stdout.splitlines():
        if line.startswith("AUDIT_FAILS "):
            audit_line = line
        elif line.startswith("ACCEPT ") or line.startswith("NEEDS_PATCH ") or line.startswith("REJECT "):
            verdict = line
        elif line.startswith("replies "):
            replies = line.split()[1]
    return (cert, p0, p.returncode, dt, replies, audit_line, verdict)

def main():
    p0_name = sys.argv[1] if len(sys.argv) > 1 else "A1"
    workers = int(sys.argv[2]) if len(sys.argv) > 2 else 14
    col = "ABCDEFGHIJKLMNO".index(p0_name[0])
    row = 15 - int(p0_name[1:])
    p0_cell = row * 15 + col

    cert_map, cert_paths = load_certs()
    tasks = build_tasks(p0_cell, cert_map)
    print(f"Auditing {len(tasks)} minimal (cert, p0_prime) pairs for {p0_name} ({p0_cell}) using {workers} workers...", flush=True)
    t_all = time.time()
    results = []
    with ProcessPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(run_one, (c, p0, cert_paths[c])) for (c, p0) in tasks]
        for i, fut in enumerate(as_completed(futs), 1):
            res = fut.result()
            results.append(res)
            cert, p0, rc, dt, rep, al, vd = res
            if i <= 8 or i % 20 == 0 or i == len(tasks) or rc != 0 or vd.startswith("ACCEPT"):
                print(f"[{i:3d}/{len(tasks)}] {cert:3s}+{label(p0):3s} rc={rc} {dt:5.1f}s rep={rep} {al} {vd}", flush=True)

    results.sort()
    out_path = f"/Users/hkk/code/toys/wuziqi/solver/audit_{p0_name.lower()}.tsv"
    tot_all = tot_und = tot_sym = tot_other = rejects = accepts = 0
    tot_rep = 0
    with open(out_path, "w") as f:
        f.write("cert\tp0\tp0_label\trc\tdt\treplies\ttotal\tundischarged\tmove_occ\tline\twfive\tvcf\tfull\tsympos\tbound\tverdict\n")
        for cert, p0, rc, dt, rep, al, vd in results:
            kv = {}
            for tok in al.split()[1:]:
                k, v = tok.split("=")
                kv[k] = int(v)
            t = kv.get("total", -1)
            u = kv.get("undischarged", -1)
            sy = kv.get("sympos", -1)
            mo = kv.get("move_occ", -1)
            li = kv.get("line", -1)
            wf = kv.get("wfive", -1)
            vc = kv.get("vcf", -1)
            fu = kv.get("full", -1)
            bo = kv.get("bound", -1)
            oth = t - u - sy if t >= 0 else -1
            if rc != 0: rejects += 1
            if vd.startswith("ACCEPT"): accepts += 1
            if rep.isdigit(): tot_rep += int(rep)
            if t >= 0:
                tot_all += t; tot_und += u; tot_sym += sy; tot_other += oth
            f.write(f"{cert}\t{p0}\t{label(p0)}\t{rc}\t{dt:.2f}\t{rep}\t{t}\t{u}\t{mo}\t{li}\t{wf}\t{vc}\t{fu}\t{sy}\t{bo}\t{vd}\n")

    print(f"DONE {p0_name} in {time.time()-t_all:.1f}s | pairs={len(results)} accepts={accepts} rejects={rejects}", flush=True)
    print(f"TOTAL replies={tot_rep} fails={tot_all} undischarged={tot_und} sympos={tot_sym} other={tot_other}", flush=True)
    print(f"Saved to {out_path}", flush=True)

if __name__ == "__main__":
    main()
