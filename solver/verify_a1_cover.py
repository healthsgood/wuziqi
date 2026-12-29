#!/usr/bin/env python3
"""Verify that certs/a1/*.gkpc covers ALL 223 legal Black 3rd moves 3.B q
after 1.B A1, 2.W H8 (via D4 symmetry + color swap -> B:{H8}, W:{q', p0'}),
and run strict gkpc_check_p0 on every certificate in the chosen cover if --check is given.
"""
import glob, hashlib, json, os, struct, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

SIZE = 15
H8 = 112
A1 = 210
DIR = "/Users/hkk/code/toys/wuziqi/certs/a1"
CHECK_BIN = "/Users/hkk/code/toys/wuziqi/solver/gkpc_check_p0"

def sym_apply(s, c):
    r, col = divmod(c, SIZE)
    m = SIZE - 1
    imgs = [(r,col),(col,m-r),(m-r,m-col),(m-col,r),(r,m-col),(m-r,col),(col,r),(m-col,m-r)]
    nr, nc = imgs[s]
    return nr * SIZE + nc

def label(c):
    return "ABCDEFGHIJKLMNO"[c % SIZE] + str(SIZE - c // SIZE)

def read_header(path):
    with open(path, "rb") as f:
        raw = f.read(32)
    magic, ver, sz, rule, vcf, nc, rid, rsym, nb = struct.unpack("<4sBBBBIIBB", raw[:18])
    assert magic == b"GKPC" and ver == 1 and sz == 15 and rule == 0
    bs = list(raw[18:18+nb])
    nw = raw[18+nb]
    ws = list(raw[18+nb+1:18+nb+1+nw])
    return {"path": path, "vcf_cap": vcf, "nodes": nc, "bs": bs, "ws": ws, "bytes": os.path.getsize(path)}

def main():
    do_check = "--check" in sys.argv
    p0_cell = A1
    if len(sys.argv) > 1 and not sys.argv[1].startswith("-"):
        nm = sys.argv[1]
        p0_cell = (15 - int(nm[1:])) * 15 + "ABCDEFGHIJKLMNO".index(nm[0])
    target_dir = sys.argv[2] if len(sys.argv) > 2 and not sys.argv[2].startswith("-") else DIR

    avail = {}
    for p in sorted(glob.glob(os.path.join(target_dir, "*.gkpc"))):
        h = read_header(p)
        if len(h["bs"]) == 1 and h["bs"][0] == H8 and len(h["ws"]) == 2:
            key = frozenset(h["ws"])
            avail[key] = h

    print(f"Found {len(avail)} valid (B={{H8}}, W={{q',p0'}}) .gkpc files in {target_dir}")
    coverage = {}
    missing = []
    used_files = set()
    for q in range(225):
        if q in (H8, p0_cell):
            continue
        hit = None
        for s in range(8):
            k = frozenset([sym_apply(s, q), sym_apply(s, p0_cell)])
            if k in avail:
                hit = (s, avail[k])
                break
        if hit is None:
            missing.append((q, label(q)))
        else:
            s, h = hit
            coverage[q] = {"q_label": label(q), "sym": s, "file": os.path.basename(h["path"]),
                           "ws": [label(x) for x in h["ws"]]}
            used_files.add(h["path"])

    print(f"Covered 3.B q moves: {len(coverage)} / 223")
    if missing:
        print(f"MISSING ({len(missing)}): {missing[:20]}")
        sys.exit(1)

    print(f"Unique .gkpc files needed for complete cover: {len(used_files)}")
    manifest = {"p0": label(p0_cell), "p0_cell": p0_cell, "cover_size": len(used_files),
                "total_q": len(coverage), "files": {}, "q_map": coverage}
    if do_check:
        def chk(p):
            cp = subprocess.run([CHECK_BIN, p], capture_output=True, text=True)
            sha = hashlib.sha256(open(p, "rb").read()).hexdigest()
            acc = next((l for l in cp.stdout.splitlines() if l.startswith("ACCEPT ") or l.startswith("REJECT ")), "ERR")
            return (p, cp.returncode, sha, acc, os.path.getsize(p))
        max_b = 0
        tot_sz = 0
        bad = 0
        with ThreadPoolExecutor(max_workers=14) as ex:
            for p, rc, sha, acc, sz in ex.map(chk, sorted(used_files)):
                tot_sz += sz
                if rc != 0:
                    bad += 1
                    print(f"BAD {os.path.basename(p)}: {acc}")
                else:
                    b = int(acc.split("=")[1])
                    if b > max_b: max_b = b
                    manifest["files"][os.path.basename(p)] = {"sha256": sha, "bytes": sz, "bound": b}
        print(f"STRICT CHECK: {len(used_files)-bad}/{len(used_files)} ACCEPT | max_root_bound={max_b} | total={tot_sz/1024/1024:.1f} MB")
        if bad:
            sys.exit(1)
        out_m = os.path.join(target_dir, "manifest.json")
        json.dump(manifest, open(out_m, "w"), indent=2)
        print(f"Wrote {out_m}")

if __name__ == "__main__":
    main()
