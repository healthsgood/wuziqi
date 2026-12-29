#!/usr/bin/env python3
"""Splice standalone sub-certificates (e.g., missing root edge replies) into a base GKPC v1.1 cert.

Usage:
  gkpc_splice_root.py BASE.gkpc OUT.gkpc CELL=SUB.gkpc [CELL2=SUB2.gkpc ...]

Each CELL is in global coordinates (e.g. O15); it is mapped into BASE's root local frame
via inv(base.root_sym) before inserting into BASE's root node `x` list.
Each SUB.gkpc must have B = base.B + {base.root_move} and W = base.W + {CELL} (order-independent).
Outputs a pure standard GKPC v1.1 certificate with unreachable nodes removed.
"""
import struct, sys

SIZE = 15
def sym_apply(s, c):
    r, col = divmod(c, SIZE)
    m = SIZE - 1
    imgs = [(r,col),(col,m-r),(m-r,m-col),(m-col,r),(r,m-col),(m-r,col),(col,r),(m-col,m-r)]
    nr, nc = imgs[s]
    return nr * SIZE + nc

SYM_INV = [0, 3, 2, 1, 4, 5, 6, 7]
SYM_COMP = [[next(c for c in range(8) if all(sym_apply(a, sym_apply(b, p)) == sym_apply(c, p) for p in range(225)))
             for b in range(8)] for a in range(8)]

def cell_of(s):
    if s.isdigit(): return int(s)
    return (15 - int(s[1:])) * 15 + "ABCDEFGHIJKLMNO".index(s[0])

def cell_lbl(c):
    return "ABCDEFGHIJKLMNO"[c % SIZE] + str(SIZE - c // SIZE)

def parse_gkpc(path):
    data = open(path, "rb").read()
    pos = 0
    magic, ver, sz, rule, vcf, nc, rid, rsym, nb = struct.unpack_from("<4sBBBBIIBB", data, pos); pos += 18
    assert magic == b"GKPC" and ver == 1 and sz == 15 and rule == 0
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
    def rd_tmpls():
        nonlocal pos
        n = data[pos]; pos += 1
        out = []
        for _ in range(n):
            mv = data[pos]; pos += 1
            ln = data[pos]; line = data[pos+1:pos+1+ln]; pos += 1 + ln
            subs = rd_tmpls()
            out.append((mv, line, subs))
        return out
    nodes = []
    for _ in range(nc):
        tag, bnd = data[pos], data[pos+1]; pos += 2
        if tag == 2:
            nodes.append((tag, bnd, 0, b"", [], []))
            continue
        mv = 0
        if tag == 1:
            mv = data[pos]; pos += 1
        ln = data[pos]; line = data[pos+1:pos+1+ln]; pos += 1 + ln
        defs = rd_tmpls()
        xc = data[pos]; pos += 1
        xs = []
        for _ in range(xc):
            c = data[pos]; pos += 1
            ref = rd_varint()
            xs.append((c, ref >> 3, ref & 7))
        nodes.append((tag, bnd, mv, line, defs, xs))
    assert pos == len(data), f"trailing bytes in {path}: {pos} != {len(data)}"
    return {"vcf": vcf, "rid": rid, "rsym": rsym, "bs": bs, "ws": ws, "nodes": nodes}

def wr_varint(buf, v):
    while True:
        b = v & 0x7F
        v >>= 7
        if v:
            buf.append(b | 0x80)
        else:
            buf.append(b)
            return

def wr_tmpls(buf, ts):
    buf.append(len(ts))
    for mv, line, subs in ts:
        buf.append(mv)
        buf.append(len(line))
        buf.extend(line)
        wr_tmpls(buf, subs)

def main():
    if len(sys.argv) < 4:
        print("usage: gkpc_splice_root.py BASE.gkpc OUT.gkpc CELL=SUB.gkpc ...", file=sys.stderr)
        sys.exit(2)
    base_path, out_path = sys.argv[1], sys.argv[2]
    base = parse_gkpc(base_path)
    nodes = list(base["nodes"])
    rid, rsym = base["rid"], base["rsym"]
    rtag, rbnd, rmv, rline, rdefs, rxs = nodes[rid]
    assert rtag == 1, "base root must be tag=1 (M)"
    global_rmv = sym_apply(rsym, rmv)
    exp_b = frozenset(base["bs"] + [global_rmv])
    xmap = {c: (ch, s) for c, ch, s in rxs}
    max_vcf = base["vcf"]
    max_bnd = rbnd

    for spec in sys.argv[3:]:
        cname, spath = spec.split("=", 1)
        gcell = cell_of(cname)
        lcell = sym_apply(SYM_INV[rsym], gcell)
        sub = parse_gkpc(spath)
        assert frozenset(sub["bs"]) == exp_b, f"{spath}: B mismatch {sub['bs']} vs {sorted(exp_b)}"
        exp_w = frozenset(base["ws"] + [gcell])
        assert frozenset(sub["ws"]) == exp_w, f"{spath}: W mismatch {sub['ws']} vs {sorted(exp_w)}"
        if sub["vcf"] > max_vcf: max_vcf = sub["vcf"]
        off = len(nodes)
        for tag, bnd, mv, line, defs, xs in sub["nodes"]:
            nodes.append((tag, bnd, mv, line, defs, [(c, ch + off, s) for c, ch, s in xs]))
        sub_rid = sub["rid"] + off
        edge_sym = SYM_COMP[SYM_INV[rsym]][sub["rsym"]]
        xmap[lcell] = (sub_rid, edge_sym)
        sub_bnd = sub["nodes"][sub["rid"]][1]
        if sub_bnd + 2 > max_bnd:
            max_bnd = sub_bnd + 2
        print(f"  spliced {cell_lbl(gcell)} (local {cell_lbl(lcell)}) from {spath}: +{len(sub['nodes'])} nodes, sub_bnd={sub_bnd}")

    assert max_bnd <= 225, f"bound overflow {max_bnd}"
    new_rxs = [(c, xmap[c][0], xmap[c][1]) for c in sorted(xmap)]
    nodes[rid] = (rtag, max_bnd, rmv, rline, rdefs, new_rxs)

    # GC unreachable nodes
    reach = [False] * len(nodes)
    stk = [rid]
    reach[rid] = True
    while stk:
        u = stk.pop()
        for _, ch, _ in nodes[u][5]:
            if not reach[ch]:
                reach[ch] = True
                stk.append(ch)
    remap = [-1] * len(nodes)
    fnc = 0
    for i, r in enumerate(reach):
        if r:
            remap[i] = fnc
            fnc += 1

    buf = bytearray()
    buf.extend(b"GKPC")
    buf.extend(struct.pack("<BBBBIIBB", 1, SIZE, 0, max_vcf, fnc, remap[rid], rsym, len(base["bs"])))
    buf.extend(base["bs"])
    buf.append(len(base["ws"]))
    buf.extend(base["ws"])
    for i, (tag, bnd, mv, line, defs, xs) in enumerate(nodes):
        if not reach[i]: continue
        buf.append(tag); buf.append(bnd)
        if tag == 2: continue
        if tag == 1: buf.append(mv)
        buf.append(len(line)); buf.extend(line)
        wr_tmpls(buf, defs)
        buf.append(len(xs))
        for c, ch, s in xs:
            buf.append(c)
            wr_varint(buf, (remap[ch] << 3) | s)
    with open(out_path, "wb") as f:
        f.write(buf)
    print(f"WROTE {out_path} ({len(buf)} bytes, {fnc} nodes, root_x={len(new_rxs)}, root_bound={max_bnd}, vcf={max_vcf})")

if __name__ == "__main__":
    main()
