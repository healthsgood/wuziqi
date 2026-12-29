#!/usr/bin/env python3
"""Convert solver9/w7_*.txt and solver9/b7_*.txt into Lean 4 BitCert7 modules."""
import os
import re

ROOT = "/Users/hkk/code/toys/wuziqi"
SRC = os.path.join(ROOT, "solver9")
OUT_DIR = os.path.join(ROOT, "lean", "Wuziqi", "SevenBySeven")
os.makedirs(OUT_DIR, exist_ok=True)

REPS = [
    (0, 0), (1, 0), (1, 1),
    (2, 0), (2, 1), (2, 2),
    (3, 0), (3, 1), (3, 2), (3, 3),
]

def idx7(r, c):
    return r * 7 + c

# D4 group elements on 7x7 as compositions of T (transpose) and H (flipH)
# V = T H T
def sym_T(p): return (p[1], p[0])
def sym_H(p): return (p[0], 6 - p[1])
def sym_V(p): return (6 - p[0], p[1])

def apply_syms(p, seq):
    for ch in seq:
        if ch == 'T': p = sym_T(p)
        elif ch == 'H': p = sym_H(p)
        elif ch == 'V': p = sym_V(p)
    return p

# Stabilizer generators fixing p0 (each is an InvSym sequence)
def stab_seqs(p0):
    r, c = p0
    seqs = [""]
    if r == 3 and c == 3:
        seqs = ["", "T", "H", "V", "TH", "HT", "HV", "THV"]
    elif r == c:
        seqs = ["", "T"]
    elif r == 3:
        seqs = ["", "V"]
    elif c == 3:
        seqs = ["", "H"]
    for s in seqs:
        assert apply_syms(p0, s) == p0, (p0, s)
    return seqs

TOKEN_RE = re.compile(r'\.stepPair|\.pairLeaf|\.step|\.esLeaf|\(|\)|\[|\]|,|\d+')

def parse_defcert(text):
    """Parse DefCert text into (kind, ...), converting coords to idx7."""
    toks = TOKEN_RE.findall(text)
    pos = [0]
    def peek(): return toks[pos[0]] if pos[0] < len(toks) else None
    def eat(exp=None):
        t = toks[pos[0]]
        if exp is not None and t != exp:
            raise ValueError(f"Expected {exp!r}, got {t!r} at {pos[0]}: {toks[max(0,pos[0]-5):pos[0]+5]}")
        pos[0] += 1
        return t
    def parse_pos():
        eat('(')
        r = int(eat())
        eat(',')
        c = int(eat())
        eat(')')
        return idx7(r, c)
    def parse_pairs():
        eat('[')
        ps = []
        while peek() != ']':
            eat('(')
            u = parse_pos()
            eat(',')
            v = parse_pos()
            eat(')')
            ps.append((u, v))
            if peek() == ',':
                eat(',')
        eat(']')
        return ps
    def parse_node():
        eat('(')
        k = eat()
        if k == '.pairLeaf':
            ps = parse_pairs()
            eat(')')
            return ('pair', ps)
        elif k == '.stepPair':
            d = parse_pos()
            ps = parse_pairs()
            eat(')')
            return ('stepPair', d, ps)
        elif k == '.step':
            d = parse_pos()
            eat('[')
            reps = []
            while peek() != ']':
                eat('(')
                m = parse_pos()
                eat(',')
                sub = parse_node()
                eat(')')
                reps.append((m, sub))
                if peek() == ',':
                    eat(',')
            eat(']')
            # trailing .esLeaf fallback
            eat('.esLeaf')
            eat(')')
            return ('step', d, reps)
        else:
            raise ValueError(f"Unknown node {k!r}")
    node = parse_node()
    assert pos[0] == len(toks), f"Leftover tokens at {pos[0]}/{len(toks)}: {toks[pos[0]:pos[0]+5]}"
    return node

def max_depth(node):
    if node[0] in ('pair', 'stepPair'):
        return 0
    return 1 + max((max_depth(sub) for _, sub in node[2]), default=0)

def count_leaves(node):
    if node[0] in ('pair', 'stepPair'):
        return 1
    return sum(count_leaves(sub) for _, sub in node[2])

def emit_bcert_defs(node):
    """Emit small `private def n_k : BCert` terms so Lean never hits maxRecDepth/maxHeartbeats."""
    defs = []
    counter = [0]
    def go(n):
        if n[0] == 'pair':
            ps = ",".join(f"({u},{v})" for u, v in n[1])
            return f".pair [{ps}]"
        elif n[0] == 'stepPair':
            ps = ",".join(f"({u},{v})" for u, v in n[2])
            return f".stepPair {n[1]} [{ps}]"
        else:
            d = n[1]
            reps = n[2]
            children = []
            for m, sub in reps:
                children.append(f"({m}, {go(sub)})")
            name = f"n_{counter[0]}"
            counter[0] += 1
            body = ",\n  ".join(children)
            defs.append(f"private def {name} : BCert := .step {d} [\n  {body}\n]")
            return name
    top = go(node)
    return defs, top

def lean_sym_apply_expr(seq, var):
    """Apply InvSym sequence to `¬ Wins ...` hypothesis (in reverse order)."""
    # In Lean, σ.wins_applyBoard_iff gives Wins (σ b) ↔ Wins b.
    # For a board with b₀ = empty.set p₀ black, b = b₀.set w white,
    # applying σ gives empty.set (σ p₀) black |>.set (σ w) white.
    expr = var
    for ch in seq:
        if ch == 'T':
            expr = f"symT_wins7 ({expr})"
        elif ch == 'H':
            expr = f"symH_wins7 ({expr})"
        elif ch == 'V':
            expr = f"symV_wins7 ({expr})"
    return expr

# Check and emit all W certs
for (r0, c0) in REPS:
    tag = f"{r0}{c0}"
    p0_i = idx7(r0, c0)
    with open(os.path.join(SRC, f"w7_{tag}.txt")) as f:
        text = f.read().strip()
    node = parse_defcert(text)
    fuel = max_depth(node)
    leaves = count_leaves(node)
    mod_name = f"W{tag}"
    out_path = os.path.join(OUT_DIR, f"{mod_name}.lean")
    # Put one theorem proving checkBCert fuel (bit7 p0_i) 0 cert = true
    wdefs, wtop = emit_bcert_defs(node)
    wdefs_str = "\n\n".join(wdefs)
    code = f"""import Wuziqi.BitCert7

namespace Wuziqi.SevenBySeven.{mod_name}

open Wuziqi.BitCert7

{wdefs_str}

def cert : BCert := {wtop}

theorem ok : checkBCert {fuel} (bit7 {p0_i}) 0 cert = true := by native_decide

theorem not_blackWin : ¬ BlackWin 7 ({r0}, {c0}) := by
  have hdisj : (bit7 {p0_i} &&& (0 : UInt64)) = 0 := by decide
  have h := checkBCert_sound {fuel} (bit7 {p0_i}) 0 .white cert hdisj ok
  have hb : toBoard (bit7 {p0_i}) 0 .white = Board.empty.set ({r0}, {c0}) .black := by
    have : toBoard 0 0 .white = Board.empty := by funext p; simp [toBoard, hasBit_zero _ (Nat.lt_trans (idx7_lt p) (by omega)), Board.empty]
    have hset := toBoard_set_opp (opp := 0) (defn := 0) (defP := .white) (i := {p0_i}) (by omega)
    simp only [UInt64.zero_or, Player.opp] at hset
    rw [← hset, this]; rfl
  rwa [hb] at h

end Wuziqi.SevenBySeven.{mod_name}
"""
    with open(out_path, "w") as f:
        f.write(code)
    print(f"{mod_name}: fuel={fuel} leaves={leaves:5d} size={len(code):8d}B")

# Check and emit all B certs
for (r0, c0) in REPS:
    tag = f"{r0}{c0}"
    p0_i = idx7(r0, c0)
    entries = {}
    with open(os.path.join(SRC, f"b7_{tag}.txt")) as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            parts = line.split(None, 2)
            rw, cw = int(parts[0]), int(parts[1])
            entries[(rw, cw)] = parse_defcert(parts[2])
    seqs = stab_seqs((r0, c0))
    # Verify every non-p0 cell maps to an entry via some s in seqs
    full_map = {}
    for r in range(7):
        for c in range(7):
            if (r, c) == (r0, c0):
                continue
            if (r, c) in entries:
                full_map[(r, c)] = ((r, c), "")
            else:
                found = None
                for s in seqs:
                    mp = apply_syms((r, c), s)
                    if mp in entries:
                        found = (mp, s)
                        break
                assert found is not None, f"Missing sym for {(r0,c0)} -> {(r,c)}"
                full_map[(r, c)] = found

    fuel = max(max_depth(n) for n in entries.values())
    leaves = sum(count_leaves(n) for n in entries.values())
    mod_name = f"B{tag}"
    out_path = os.path.join(OUT_DIR, f"{mod_name}.lean")

    # Build small helper `private def n_k : BCert` terms for every `.step` node!
    all_defs = []
    cert_items = []
    def_counter = [0]
    def emit_node(n):
        if n[0] == 'pair':
            ps = ",".join(f"({u},{v})" for u, v in n[1])
            return f".pair [{ps}]"
        elif n[0] == 'stepPair':
            ps = ",".join(f"({u},{v})" for u, v in n[2])
            return f".stepPair {n[1]} [{ps}]"
        else:
            d = n[1]
            children = [f"({m}, {emit_node(sub)})" for m, sub in n[2]]
            name = f"n_{def_counter[0]}"
            def_counter[0] += 1
            body = ",\n  ".join(children)
            all_defs.append(f"private def {name} : BCert := .step {d} [\n  {body}\n]")
            return name
    for (rw, cw), node in sorted(entries.items()):
        wi = idx7(rw, cw)
        cert_items.append(f"  ({wi}, {emit_node(node)})")
    bdefs_str = "\n".join(all_defs)
    certs_str = ",\n".join(cert_items)

    # Emit exact theorem `not_whiteWin : ¬ WhiteWin 7 (r0, c0)`
    code = f"""import Wuziqi.BitCert7
import Wuziqi.Symmetry

namespace Wuziqi.SevenBySeven.{mod_name}

open Wuziqi.BitCert7

{bdefs_str}

def certs : List (UInt8 × BCert) := [
{certs_str}
]

def checkList : List (UInt8 × BCert) → Bool
  | [] => true
  | (wi, c) :: rest =>
    let w := wi.toNat
    (w < 49 && w != {p0_i} && checkBCert {fuel} (bit7 w) (bit7 {p0_i}) c) && checkList rest

theorem ok : checkList certs = true := by native_decide

private theorem checkList_sound : ∀ (l : List (UInt8 × BCert)) (wi : UInt8) (c : BCert),
    checkList l = true → (wi, c) ∈ l →
    wi.toNat < 49 ∧ wi.toNat ≠ {p0_i} ∧ checkBCert {fuel} (bit7 wi.toNat) (bit7 {p0_i}) c = true := by
  intro l wi c hl hmem
  induction l with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨k, ck⟩
    unfold checkList at hl
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hl
    rcases List.mem_cons.mp hmem with heq | htl
    · cases heq; exact ⟨hl.1.1.1, hl.1.1.2, hl.1.2⟩
    · exact ih hl.2 htl

private theorem base_board (wi : Nat) (hwi : wi < 49) (_hne : wi ≠ {p0_i}) :
    toBoard (bit7 wi) (bit7 {p0_i}) .black =
      (Board.empty.set ({r0}, {c0}) .black).set (posOfIdx wi hwi) .white := by
  have he : toBoard 0 0 .black = Board.empty := by
    funext p; simp [toBoard, hasBit_zero _ (Nat.lt_trans (idx7_lt p) (by omega)), Board.empty]
  have hs1 := toBoard_set_def (opp := 0) (defn := 0) (defP := .black) (i := {p0_i}) (by omega)
    (hasBit_zero _ (by omega))
  simp only [UInt64.zero_or] at hs1
  have hs2 := toBoard_set_opp (opp := 0) (defn := bit7 {p0_i}) (defP := .black) (i := wi) hwi
  simp only [UInt64.zero_or, Player.opp] at hs2
  rw [← hs2, ← hs1, he]; rfl

private theorem listed_ok (wi : UInt8) (c : BCert) (hmem : (wi, c) ∈ certs) :
    ∀ hwi : wi.toNat < 49, ¬ Wins .white
      ((Board.empty.set ({r0}, {c0}) .black).set (posOfIdx wi.toNat hwi) .white) .black := by
  intro hwi
  obtain ⟨_, hne, hchk⟩ := checkList_sound certs wi c ok hmem
  have hdisj : (bit7 wi.toNat &&& bit7 {p0_i}) = 0 := by
    apply (and_eq_zero_iff _ _).mpr
    intro i hi ⟨h1, h2⟩
    rw [hasBit_bit7 _ _ (by omega) hi, decide_eq_true_eq] at h1 h2
    exact hne (by omega)
  have h := checkBCert_sound {fuel} (bit7 wi.toNat) (bit7 {p0_i}) .black c hdisj hchk
  rwa [base_board wi.toNat hwi hne] at h

private theorem all_replies (r c : Nat) (hr : r < 7) (hc : c < 7) (hne : (r, c) ≠ ({r0}, {c0})) :
    ¬ Wins .white ((Board.empty.set ({r0}, {c0}) .black).set (⟨r, hr⟩, ⟨c, hc⟩) .white) .black := by
"""
    sorted_entries = sorted(entries.keys())
    entry_pos = {rc: i for i, rc in enumerate(sorted_entries)}

    if any(ch == 'V' for _, s in full_map.values() for ch in s):
        code += f"""  have hflipV : ∀ (w : Pos 7),
      ¬ Wins .white ((Board.empty.set ({r0}, {c0}) .black).set (⟨6 - w.1.val, by omega⟩, w.2) .white) .black →
      ¬ Wins .white ((Board.empty.set ({r0}, {c0}) .black).set w .white) .black := by
    intro w hw hw'
    apply hw
    have h1 := ((transposeSym 7).wins_applyBoard_iff .white _ .black).mpr hw'
    have h2 := ((flipHSym 7).wins_applyBoard_iff .white _ .black).mpr h1
    have h3 := ((transposeSym 7).wins_applyBoard_iff .white _ .black).mpr h2
    simp only [InvSym.applyBoard_set, InvSym.applyBoard_empty] at h3
    have hp1 : (transposeSym 7).f ((flipHSym 7).f ((transposeSym 7).f ({r0}, {c0}))) = ({r0}, {c0}) := by decide
    have hp2 : (transposeSym 7).f ((flipHSym 7).f ((transposeSym 7).f w)) = (⟨6 - w.1.val, by omega⟩, w.2) := by
      rcases w with ⟨wr, wc⟩; exact Prod.ext (Fin.ext (by dsimp [transposeSym, flipHSym])) rfl
    rw [hp1, hp2] at h3; exact h3
"""
    if any(ch == 'H' for _, s in full_map.values() for ch in s):
        code += f"""  have hflipH : ∀ (w : Pos 7),
      ¬ Wins .white ((Board.empty.set ({r0}, {c0}) .black).set (w.1, ⟨6 - w.2.val, by omega⟩) .white) .black →
      ¬ Wins .white ((Board.empty.set ({r0}, {c0}) .black).set w .white) .black := by
    intro w hw hw'
    apply hw
    have h1 := ((flipHSym 7).wins_applyBoard_iff .white _ .black).mpr hw'
    simp only [InvSym.applyBoard_set, InvSym.applyBoard_empty] at h1
    have hp1 : (flipHSym 7).f ({r0}, {c0}) = ({r0}, {c0}) := by decide
    have hp2 : (flipHSym 7).f w = (w.1, ⟨6 - w.2.val, by omega⟩) := by
      rcases w with ⟨wr, wc⟩; exact Prod.ext rfl (Fin.ext (by dsimp [flipHSym]))
    rw [hp1, hp2] at h1; exact h1
"""
    if any(ch == 'T' for _, s in full_map.values() for ch in s):
        code += f"""  have htrans : ∀ (w : Pos 7),
      ¬ Wins .white ((Board.empty.set ({r0}, {c0}) .black).set (w.2, w.1) .white) .black →
      ¬ Wins .white ((Board.empty.set ({r0}, {c0}) .black).set w .white) .black := by
    intro w hw hw'
    apply hw
    have h1 := ((transposeSym 7).wins_applyBoard_iff .white _ .black).mpr hw'
    simp only [InvSym.applyBoard_set, InvSym.applyBoard_empty] at h1
    have hp1 : (transposeSym 7).f ({r0}, {c0}) = ({r0}, {c0}) := by decide
    have hp2 : (transposeSym 7).f w = (w.2, w.1) := by
      rcases w with ⟨wr, wc⟩; rfl
    rw [hp1, hp2] at h1; exact h1
"""

    code += f"""  have hmem_at : ∀ (k : Nat) (hk : k < certs.length) (p : Pos 7),
      posOfIdx (certs[k]'hk).1.toNat (checkList_sound certs _ _ ok (List.getElem_mem hk)).1 = p →
      ¬ Wins .white ((Board.empty.set ({r0}, {c0}) .black).set p .white) .black := by
    intro k hk p hp; subst hp
    exact listed_ok (certs[k]'hk).1 (certs[k]'hk).2 (List.getElem_mem hk) _
"""
    code += "  match r, c, hr, hc, hne with\n"
    for r in range(7):
        for c in range(7):
            if (r, c) == (r0, c0):
                code += f"  | {r}, {c}, _, _, hne => exact absurd rfl hne\n"
            else:
                (mr, mc), seq = full_map[(r, c)]
                k = entry_pos[(mr, mc)]
                base = f"hmem_at {k} (by decide) ({mr}, {mc}) rfl"
                if seq == "":
                    code += f"  | {r}, {c}, _, _, _ => exact {base}\n"
                else:
                    wrap = base
                    for ch in reversed(seq):
                        fn = {'T': 'htrans', 'H': 'hflipH', 'V': 'hflipV'}[ch]
                        wrap = f"{fn} _ ({wrap})"
                    code += f"  | {r}, {c}, _, _, _ => exact {wrap}\n"
    code += """  | r + 7, _, hr, _, _ => omega
  | _, c + 7, _, hc, _ => omega

theorem not_whiteWin : ¬ WhiteWin 7 (""" + f"{r0}, {c0}" + """) := by
  intro hw
  cases hw with
  | now hwin _ => exact not_wonBy_single (""" + f"{r0}, {c0}" + """) .black .white hwin
  | step_opp _ _ _ hall =>
    intro
    -- handled below
"""
    # Oops, fix the `not_whiteWin` proof cleanly without trailing `intro`!
    code = code.rsplit("theorem not_whiteWin", 1)[0] + f"""theorem not_whiteWin : ¬ WhiteWin 7 ({r0}, {c0}) := by
  intro hw
  cases hw with
  | now hwin _ => exact not_wonBy_single ({r0}, {c0}) .black .white hwin
  | step_target m _ hm hnext =>
    have hne : (m.1.val, m.2.val) ≠ ({r0}, {c0}) := by
      intro he
      have hm_eq : m = ({r0}, {c0}) := Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))
      subst hm_eq
      rw [Board.set_self] at hm; cases hm
    exact all_replies m.1.val m.2.val m.1.isLt m.2.isLt hne hnext

end Wuziqi.SevenBySeven.{mod_name}
"""
    with open(out_path, "w") as f:
        f.write(code)
    print(f"{mod_name}: fuel={fuel} listed={len(entries):2d}/48 leaves={leaves:5d} size={len(code):8d}B")

# Emit umbrella file SevenBySeven.lean
imports = []
for (r0, c0) in REPS:
    tag = f"{r0}{c0}"
    imports.append(f"import Wuziqi.SevenBySeven.W{tag}")
    imports.append(f"import Wuziqi.SevenBySeven.B{tag}")

umbrella = "\n".join(imports) + """
import Wuziqi.Symmetry

/-!
# Wuziqi.SevenBySeven — ALL 49 First Moves on `7×7` Freestyle Gomoku Are Draws!

- Reduction logic (`drawPos_from_fundamental`, `BitCert7.checkBCert_sound`,
  `Symmetry.lean`): **100% pure Lean 4 kernel** (`0 sorry`, `0 native_decide`).
- Leaf certificate checks (`ok` theorems in `SevenBySeven.{W,B}*`):
  verified via `native_decide` on our verified `UInt64` bitboard checker
  (43,216 pairing leaves across all 10 `D₄` representatives = 49/49 first moves).
-/

namespace Wuziqi

theorem seven_by_seven_all_draw (p₀ : Pos 7) : DrawPos 7 p₀ := by
  apply drawPos_from_fundamental _ p₀
  intro r c hr hc
  have hr' : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 := by omega
  rcases hr' with h0 | h1 | h2 | h3
  · rw [show r = 0 by ext; omega, show c = 0 by ext; omega]
    exact ⟨SevenBySeven.W00.not_blackWin, SevenBySeven.B00.not_whiteWin⟩
  · have hc' : c.val = 0 ∨ c.val = 1 := by omega
    rcases hc' with c0 | c1
    · rw [show r = 1 by ext; omega, show c = 0 by ext; omega]
      exact ⟨SevenBySeven.W10.not_blackWin, SevenBySeven.B10.not_whiteWin⟩
    · rw [show r = 1 by ext; omega, show c = 1 by ext; omega]
      exact ⟨SevenBySeven.W11.not_blackWin, SevenBySeven.B11.not_whiteWin⟩
  · have hc' : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by omega
    rcases hc' with c0 | c1 | c2
    · rw [show r = 2 by ext; omega, show c = 0 by ext; omega]
      exact ⟨SevenBySeven.W20.not_blackWin, SevenBySeven.B20.not_whiteWin⟩
    · rw [show r = 2 by ext; omega, show c = 1 by ext; omega]
      exact ⟨SevenBySeven.W21.not_blackWin, SevenBySeven.B21.not_whiteWin⟩
    · rw [show r = 2 by ext; omega, show c = 2 by ext; omega]
      exact ⟨SevenBySeven.W22.not_blackWin, SevenBySeven.B22.not_whiteWin⟩
  · have hc' : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 ∨ c.val = 3 := by omega
    rcases hc' with c0 | c1 | c2 | c3
    · rw [show r = 3 by ext; omega, show c = 0 by ext; omega]
      exact ⟨SevenBySeven.W30.not_blackWin, SevenBySeven.B30.not_whiteWin⟩
    · rw [show r = 3 by ext; omega, show c = 1 by ext; omega]
      exact ⟨SevenBySeven.W31.not_blackWin, SevenBySeven.B31.not_whiteWin⟩
    · rw [show r = 3 by ext; omega, show c = 2 by ext; omega]
      exact ⟨SevenBySeven.W32.not_blackWin, SevenBySeven.B32.not_whiteWin⟩
    · rw [show r = 3 by ext; omega, show c = 3 by ext; omega]
      exact ⟨SevenBySeven.W33.not_blackWin, SevenBySeven.B33.not_whiteWin⟩

end Wuziqi
"""

with open(os.path.join(ROOT, "lean", "Wuziqi", "SevenBySeven.lean"), "w") as f:
    f.write(umbrella)
print("Generated SevenBySeven.lean + 20 submodules!")
