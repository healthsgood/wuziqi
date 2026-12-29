#!/usr/bin/env python3
"""General BlackWin 15 p0 shift-patch + root-edge splice + C/Rust dual-verification pipeline.

Works for inner-ring positions near H8:
  G8 (0,-1), G7 (1,-1), F8 (0,-2), F7 (1,-2), F6 (2,-2)

Outputs 100% standard nb=nw=1 GKPC v1.1 certificates verified by:
  1. UNMODIFIED original v2.2 C checker (solver/gkpc_check_orig)
  2. Independent Rust checker (solver/checker-rust-p0/target/release/gkpc-check3)
"""
import glob, json, os, struct, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, as_completed

SIZE = 15
H8 = 112
CERT_DIR = "/Users/hkk/code/toys/wuziqi/ext/v22/certificates/classes"
SP_BIN = "/Users/hkk/code/toys/wuziqi/solver/gkpc_shift_patch_v4"
SPLICE_BIN = "/Users/hkk/code/toys/wuziqi/solver/gkpc_splice_root.py"
C_ORIG = "/Users/hkk/code/toys/wuziqi/solver/gkpc_check_orig"
RUST_BIN = "/Users/hkk/code/toys/wuziqi/solver/checker-rust-p0/target/release/gkpc-check3"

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
    cert_map, cert_paths, cert_meta = {}, {}, {}
    for p in sorted(glob.glob(os.path.join(CERT_DIR, "*.gkpc"))):
        name = os.path.basename(p)[:-5]
        with open(p, "rb") as f:
            raw = f.read(32)
            nb = raw[17]
            nw = raw[18+nb]
            ws = list(raw[19+nb:19+nb+nw])
            cert_map[ws[0]] = name
            cert_paths[name] = p
            cert_meta[name] = ws[0]
    return cert_map, cert_paths, cert_meta

def root_x_cells(path):
    """Return (bs, ws, rsym, root_move_global, set of global cells in root x)."""
    data = open(path, "rb").read()
    pos = 0
    magic, ver, sz, rule, vcf, nc, rid, rsym, nb = struct.unpack_from("<4sBBBBIIBB", data, pos); pos += 18
    bs = list(data[pos:pos+nb]); pos += nb
    nw = data[pos]; pos += 1
    ws = list(data[pos:pos+nw]); pos += nw
    def rd_varint():
        nonlocal pos
        v = sh = 0
        while True:
            b = data[pos]; pos += 1
            v |= (b & 0x7F) << sh
            if not (b & 0x80): return v
            sh += 7
    def skip_tmpls():
        nonlocal pos
        n = data[pos]; pos += 1
        for _ in range(n):
            pos += 1
            ln = data[pos]; pos += 1 + ln
            skip_tmpls()
    for i in range(nc):
        tag, bnd = data[pos], data[pos+1]; pos += 2
        if tag == 2: continue
        mv = data[pos]; pos += 1 if tag == 1 else 0
        ln = data[pos]; pos += 1 + ln
        skip_tmpls()
        xc = data[pos]; pos += 1
        xs = []
        for _ in range(xc):
            c = data[pos]; pos += 1
            rd_varint()
            xs.append(sym_apply(rsym, c))
        if i == rid:
            return bs, ws, rsym, sym_apply(rsym, mv), set(xs)
    raise RuntimeError(f"root not found in {path}")

def build_g8_tasks(p0_cell, dr, dc, cert_map):
    """Canonical 2.W w replies for p0 under stabilizer of p0 in D4."""
    stab = [s for s in range(8) if sym_apply(s, p0_cell) == p0_cell]
    reps = sorted(set(min(sym_apply(s, w) for s in stab) for w in range(225) if w != p0_cell))
    tasks = []
    for w in reps:
        r, c = divmod(w, SIZE)
        # Inverse shift: (r - dr, c - dc)
        sr, sc = r - dr, c - dc
        if 0 <= sr < SIZE and 0 <= sc < SIZE:
            sw = sr * SIZE + sc
            hits = sorted(set((cert_map[sym_apply(s, sw)], s) for s in range(8) if sym_apply(s, sw) in cert_map))
            # Prefer identity-sym match if available, else take smallest cert/sym name
            cert, _ = hits[0]
            # Find which sym maps (H8, cert_w) -> (H8, sw)
            # We shift cert by the transformed (dr, dc)!
            tasks.append(("shift", w, cert, -1))
        else:
            # Edge-revealed reply (e.g. O8..O15 for G8): use nearest on-board cell's cert with --override-w
            cr = max(0, min(SIZE - 1, sr))
            cc = max(0, min(SIZE - 1, sc))
            sw = cr * SIZE + cc
            hits = sorted(set(cert_map[sym_apply(s, sw)] for s in range(8) if sym_apply(s, sw) in cert_map))
            tasks.append(("override", w, hits[0], w))
    return tasks

def sym_delta(s, dr, dc):
    tbl = {
        0: (dr, dc), 1: (dc, -dr), 2: (-dr, -dc), 3: (-dc, dr),
        4: (dr, -dc), 5: (-dr, dc), 6: (dc, dr), 7: (-dc, -dr),
    }
    return tbl[s]

def find_shift_spec(p0_cell, w, cert_map, cert_meta):
    """For 2.W w after 1.B p0 (shift dr=p0_r-7, dc=p0_c-7), find (cert, sym_dr, sym_dc, ov_w).
    We want sym(cert_file_frame) shifted by (sdr, sdc) to produce B={p0}, W={w}."""
    pr, pc = divmod(p0_cell, SIZE)
    dr, dc = pr - 7, pc - 7
    wr, wc = divmod(w, SIZE)
    sr, sc = wr - dr, wc - dc
    if 0 <= sr < SIZE and 0 <= sc < SIZE:
        sw = sr * SIZE + sc
        for s in range(8):
            cw = sym_apply(s, sw)
            if cw in cert_map:
                sdr, sdc = sym_delta(s, dr, dc)
                return (cert_map[cw], sdr, sdc, -1, sym_apply(s, p0_cell), sym_apply(s, w))
    # Fallback for right/bottom/etc. edge revealed by shift: clamp sw inside board & override_w
    cr, cc = max(0, min(SIZE - 1, sr)), max(0, min(SIZE - 1, sc))
    sw = cr * SIZE + cc
    for s in range(8):
        cw = sym_apply(s, sw)
        if cw in cert_map:
            sdr, sdc = sym_delta(s, dr, dc)
            return (cert_map[cw], sdr, sdc, sym_apply(s, w), sym_apply(s, p0_cell), sym_apply(s, w))
    raise RuntimeError(f"cannot map ({label(p0_cell)}, {label(w)})")

def run_one(args):
    p0_name, out_dir, w, cert, sdr, sdc, ov_w, gp0, gw, cert_path = args
    tag_name = f"{cert}_{label(gp0)}_{label(gw)}"
    out_path = os.path.join(out_dir, f"{tag_name}.gkpc")
    t0 = time.time()
    # Resume check
    if os.path.exists(out_path) and os.path.getsize(out_path) > 100000:
        rp = subprocess.run([RUST_BIN, out_path], capture_output=True, text=True)
        if rp.returncode == 0:
            acc = next((l for l in rp.stdout.splitlines() if l.startswith("ACCEPT ")), "")
            sha = next((l.split()[1] for l in rp.stdout.splitlines() if l.startswith("sha256 ")), "")
            return (tag_name, w, "CACHED_OK", time.time()-t0, os.path.getsize(out_path), acc, sha)

    base = out_path + ".base"
    fail_txt = out_path + ".fails"
    cmd = [SP_BIN, cert_path, str(sdr), str(sdc), base, "--skip-root-fail", "--dump-fails", fail_txt]
    if ov_w >= 0:
        cmd += ["--override-w", str(ov_w)]
    try:
        pp = subprocess.run(cmd, capture_output=True, text=True, timeout=900)
    except subprocess.TimeoutExpired:
        if os.path.exists(base): os.remove(base)
        return (tag_name, w, "TIMEOUT", time.time()-t0, 0, "timeout 900s", "")
    if pp.returncode != 0:
        fl = next((l.strip() for l in pp.stdout.splitlines() if "FAILS=" in l), "ERR")
        if os.path.exists(base): os.remove(base)
        return (tag_name, w, "INC", time.time()-t0, 0, fl, "")

    # Check if any root replies were skipped!
    skipped = any("SKIP_ROOT_FAIL" in l for l in pp.stdout.splitlines())
    target = base
    subs = []
    if skipped and os.path.exists(fail_txt):
        # Parse missing root wcells from fail_txt
        miss = []
        for l in open(fail_txt):
            if l.startswith("FAIL ") and "wcell=" in l:
                wc = int(l.split("wcell=")[1].strip())
                if wc >= 0: miss.append(wc)
        _, _, _, _, rxs = root_x_cells(cert_path)
        specs = []
        for mc in sorted(set(miss)):
            # Inverse-shift mc back to cert_path frame; clamp to edge if OOB
            mr, mcol = divmod(mc, SIZE)
            sr = max(0, min(SIZE - 1, mr - sdr))
            sc = max(0, min(SIZE - 1, mcol - sdc))
            src = sr * SIZE + sc
            if src not in rxs:
                # Try neighbors along the shift vector
                for d in range(1, 3):
                    for tr, tc in [(sr-d, sc), (sr+d, sc), (sr, sc-d), (sr, sc+d)]:
                        if 0 <= tr < SIZE and 0 <= tc < SIZE and tr*SIZE+tc in rxs:
                            src = tr*SIZE+tc; break
                    if src in rxs: break
            if src not in rxs:
                return (tag_name, w, "NO_SRC_SUB", time.time()-t0, 0, f"miss={label(mc)}", "")
            sub = f"{out_path}.sub_{label(mc)}"
            sub_cmd = [SP_BIN, cert_path, str(sdr), str(sdc), sub,
                       "--start-child-w", str(src), "--override-w1", str(mc)]
            if ov_w >= 0:
                sub_cmd += ["--override-w", str(ov_w)]
            try:
                sp = subprocess.run(sub_cmd, capture_output=True, text=True, timeout=120)
            except subprocess.TimeoutExpired:
                for p in subs:
                    if os.path.exists(p): os.remove(p)
                if os.path.exists(base): os.remove(base)
                return (tag_name, w, "SUB_TMO", time.time()-t0, 0, f"miss={label(mc)}", "")
            if sp.returncode != 0:
                for p in subs:
                    if os.path.exists(p): os.remove(p)
                if os.path.exists(base): os.remove(base)
                return (tag_name, w, "SUB_INC", time.time()-t0, 0, f"miss={label(mc)}", "")
            subs.append(sub)
            specs.append(f"{label(mc)}={sub}")
        pl = subprocess.run(["python3", SPLICE_BIN, base, out_path] + specs, capture_output=True, text=True)
        for p in subs:
            if os.path.exists(p): os.remove(p)
        if os.path.exists(base): os.remove(base)
        if pl.returncode != 0:
            return (tag_name, w, "SPLICE_ERR", time.time()-t0, 0, pl.stderr.strip()[:120], "")
        target = out_path
    else:
        os.rename(base, out_path)
        target = out_path
    if os.path.exists(fail_txt):
        os.remove(fail_txt)

    # Dual verify with UNMODIFIED v2.2 C checker AND Rust checker!
    try:
        cp = subprocess.run([C_ORIG, target], capture_output=True, text=True, timeout=600)
        c_acc = next((l for l in cp.stdout.splitlines() if l.startswith(("ACCEPT ", "REJECT "))), "ERR")
        rp = subprocess.run([RUST_BIN, target], capture_output=True, text=True, timeout=600)
        r_acc = next((l for l in rp.stdout.splitlines() if l.startswith(("ACCEPT ", "REJECT "))), "ERR")
        sha = next((l.split()[1] for l in rp.stdout.splitlines() if l.startswith("sha256 ")), "")
    except subprocess.TimeoutExpired:
        return (tag_name, w, "CHK_TMO", time.time()-t0, os.path.getsize(target), "checker timeout", "")
    ok = (cp.returncode == 0 and rp.returncode == 0 and c_acc == r_acc)
    if not ok:
        return (tag_name, w, "REJECT", time.time()-t0, os.path.getsize(target), f"C:{c_acc} R:{r_acc}", sha)
    return (tag_name, w, "ACCEPT_DUAL", time.time()-t0, os.path.getsize(target), r_acc, sha)

def main():
    p0_name = sys.argv[1]
    workers = int(sys.argv[2]) if len(sys.argv) > 2 else 14
    p0_cell = cell_of(p0_name)
    out_dir = f"/Users/hkk/code/toys/wuziqi/certs/{p0_name.lower()}"
    os.makedirs(out_dir, exist_ok=True)
    cert_map, cert_paths, cert_meta = load_certs()
    stab = [s for s in range(8) if sym_apply(s, p0_cell) == p0_cell]
    reps = sorted(set(min(sym_apply(s, w) for s in stab) for w in range(225) if w != p0_cell))
    # Sort easiest certs first (O15..I10 before H9..H15)
    jobs = []
    for w in reps:
        cert, sdr, sdc, ov_w, gp0, gw = find_shift_spec(p0_cell, w, cert_map, cert_meta)
        jobs.append((p0_name, out_dir, w, cert, sdr, sdc, ov_w, gp0, gw, cert_paths[cert]))
    jobs.sort(key=lambda t: (-ord(t[3][0]), -int(t[3][1:]), t[2]))
    print(f"SHIFT SWEEP {p0_name} ({p0_cell}): {len(jobs)} canonical replies | workers={workers}", flush=True)
    t_all = time.time()
    okc = incc = rejc = 0
    results = []
    with ThreadPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(run_one, j) for j in jobs]
        for i, fut in enumerate(as_completed(futs), 1):
            res = fut.result()
            results.append(res)
            tn, w, st, dt, sz, vd, sha = res
            if st in ("ACCEPT_DUAL", "CACHED_OK"): okc += 1
            elif st == "REJECT": rejc += 1
            else: incc += 1
            print(f"[{i:3d}/{len(jobs)}] {tn:14s} (w={label(w):3s}) {st:11s} {dt:5.1f}s sz={sz//1024:5d}K {vd}", flush=True)
    tsv = os.path.join(out_dir, "results.tsv")
    with open(tsv, "w") as f:
        f.write("file\tw\tstatus\tdt\tbytes\tverdict\tsha256\n")
        for tn, w, st, dt, sz, vd, sha in sorted(results):
            f.write(f"{tn}.gkpc\t{label(w)}\t{st}\t{dt:.2f}\t{sz}\t{vd}\t{sha}\n")
    print(f"DONE {p0_name} in {time.time()-t_all:.1f}s | ACCEPT_DUAL={okc}/{len(jobs)} INC={incc} REJECT={rejc}", flush=True)
    if okc == len(jobs):
        manifest = {"p0": p0_name, "p0_cell": p0_cell, "cover_size": len(results),
                    "files": {f"{tn}.gkpc": {"w": label(w), "sha256": sha, "bytes": sz, "bound": int(vd.split("=")[1])}
                              for tn, w, st, dt, sz, vd, sha in sorted(results)}}
        json.dump(manifest, open(os.path.join(out_dir, "manifest.json"), "w"), indent=2)
        print(f"WROTE {out_dir}/manifest.json (COMPLETE!)", flush=True)

if __name__ == "__main__":
    main()
