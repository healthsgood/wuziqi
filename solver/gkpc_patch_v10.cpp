/*
 * GKPC v1.1 patcher for transplanting v2.2 certificates to a root with one extra
 * White stone p0 (proving WhiteWin 15 p0 via color swap: 1.B p0, 2.W H8, 3.B q
 * -> B:{H8}, W:{q, p0'}).
 *
 * Based on Peixu Yan's GKPC format & checker (MIT license, gomoku-15x15-proof-v2.2).
 * Every output file is a pure, strict GKPC v1.1 certificate (vcf_cap=12) verified
 * independently by gkpc_check_p0 (zero sympos mismatches, zero unreachable nodes,
 * zero skipped replies).
 *
 * Build: clang++ -O3 -mcpu=native -std=c++20 -o gkpc_patch gkpc_patch.cpp
 * Usage: gkpc_patch IN.gkpc EXTRA_WHITE_CELL OUT.gkpc [--dump-fails PATH] [--max-depth D] [--node-budget B]
 */
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdarg>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>

static constexpr int SIZE = 15;
static constexpr int CELLS = 225;
static constexpr int MAX_VCF_CAP = 12;
static constexpr int MAX_LINE = 32;
static constexpr int MAX_DEFAULTS = 4;
static constexpr int MAX_DEF_DEPTH = 4;
static constexpr int MAX_BOUND = 225;

struct bb { uint64_t w[4]; };

static inline bb bb_zero() { return {{0, 0, 0, 0}}; }
static inline bb bb_and(bb a, bb b) { for (int i = 0; i < 4; i++) a.w[i] &= b.w[i]; return a; }
static inline bb bb_or(bb a, bb b) { for (int i = 0; i < 4; i++) a.w[i] |= b.w[i]; return a; }
static inline bb bb_xor(bb a, bb b) { for (int i = 0; i < 4; i++) a.w[i] ^= b.w[i]; return a; }
static inline bb bb_andnot(bb a, bb b) { for (int i = 0; i < 4; i++) a.w[i] &= ~b.w[i]; return a; }
static inline bool bb_any(bb a) { return (a.w[0] | a.w[1] | a.w[2] | a.w[3]) != 0; }
static inline bool bb_eq(bb a, bb b) { return !bb_any(bb_xor(a, b)); }
static inline int bb_pop(bb a) {
    return __builtin_popcountll(a.w[0]) + __builtin_popcountll(a.w[1]) +
           __builtin_popcountll(a.w[2]) + __builtin_popcountll(a.w[3]);
}
static inline bool bb_has(bb a, int bit) { return ((a.w[bit >> 6] >> (bit & 63)) & 1) != 0; }
static inline void bb_set(bb *a, int bit) { a->w[bit >> 6] |= 1ULL << (bit & 63); }
static inline int bb_first(bb a) {
    for (int i = 0; i < 4; i++)
        if (a.w[i]) return i * 64 + __builtin_ctzll(a.w[i]);
    return -1;
}
static inline bb bb_shr(bb a, int k) {
    bb r = bb_zero();
    int q = k >> 6, s = k & 63;
    for (int i = 0; i < 4; i++) {
        uint64_t v = 0;
        if (i + q < 4) v = a.w[i + q] >> s;
        if (s && i + q + 1 < 4) v |= a.w[i + q + 1] << (64 - s);
        r.w[i] = v;
    }
    return r;
}
static inline bb bb_shl(bb a, int k) {
    bb r = bb_zero();
    int q = k >> 6, s = k & 63;
    for (int i = 0; i < 4; i++) {
        uint64_t v = 0;
        if (i - q >= 0) v = a.w[i - q] << s;
        if (s && i - q - 1 >= 0) v |= a.w[i - q - 1] >> (64 - s);
        r.w[i] = v;
    }
    return r;
}

static const int DIR[4] = {1, 16, 17, 15};
static bb ONBOARD, VALID[4], INFLUENCE[CELLS];
static int CELL_BIT[CELLS], BIT_CELL[256];
static int SYMT[8][CELLS];
static const int SYM_INV[8] = {0, 3, 2, 1, 4, 5, 6, 7};
static int SYM_COMP[8][8];

static void init_tables() {
    for (int i = 0; i < 256; i++) BIT_CELL[i] = -1;
    ONBOARD = bb_zero();
    for (int c = 0; c < CELLS; c++) {
        int b = (c / SIZE) * 16 + c % SIZE;
        CELL_BIT[c] = b;
        BIT_CELL[b] = c;
        bb_set(&ONBOARD, b);
    }
    for (int d = 0; d < 4; d++) {
        VALID[d] = bb_zero();
        for (int c = 0; c < CELLS; c++) {
            int r = c / SIZE, col = c % SIZE, ok = 1;
            for (int i = 0; i < 5 && ok; i++) {
                int rr = r, cc = col;
                if (DIR[d] == 1) cc += i;
                else if (DIR[d] == 16) rr += i;
                else if (DIR[d] == 17) { rr += i; cc += i; }
                else { rr += i; cc -= i; }
                ok = rr >= 0 && rr < SIZE && cc >= 0 && cc < SIZE;
            }
            if (ok) bb_set(&VALID[d], CELL_BIT[c]);
        }
    }
    for (int c = 0; c < CELLS; c++) {
        int r = c / SIZE, col = c % SIZE, m = SIZE - 1;
        int img[8][2] = {{r, col}, {col, m - r}, {m - r, m - col}, {m - col, r},
                         {r, m - col}, {m - r, col}, {col, r}, {m - col, m - r}};
        for (int s = 0; s < 8; s++) SYMT[s][c] = img[s][0] * SIZE + img[s][1];
    }
    for (int a = 0; a < 8; a++)
        for (int b = 0; b < 8; b++)
            for (int c = 0; c < 8; c++) {
                int ok = 1;
                for (int p = 0; p < CELLS; p++) if (SYMT[a][SYMT[b][p]] != SYMT[c][p]) { ok = 0; break; }
                if (ok) { SYM_COMP[a][b] = c; break; }
            }
    // Precompute INFLUENCE[cell]: all board cells sharing at least one 5-in-a-row window with `cell`
    for (int c = 0; c < CELLS; c++) {
        INFLUENCE[c] = bb_zero();
        int r = c / SIZE, col = c % SIZE;
        for (int d = 0; d < 4; d++) {
            int dr = (d == 0) ? 0 : 1;
            int dc = (d == 0) ? 1 : (d == 1 ? 0 : (d == 2 ? 1 : -1));
            for (int off = -4; off <= 0; off++) {
                int sr = r + off * dr, sc = col + off * dc;
                int er = sr + 4 * dr, ec = sc + 4 * dc;
                if (sr >= 0 && sr < SIZE && sc >= 0 && sc < SIZE &&
                    er >= 0 && er < SIZE && ec >= 0 && ec < SIZE) {
                    for (int i = 0; i < 5; i++)
                        bb_set(&INFLUENCE[c], CELL_BIT[(sr + i * dr) * SIZE + (sc + i * dc)]);
                }
            }
        }
    }
}

static inline void scan_all(bb own, bb opp, bb *fives, bb *fours, bb *threes) {
    bb f = bb_zero(), t4 = bb_zero(), t3 = bb_zero();
    for (int d = 0; d < 4; d++) {
        int s = DIR[d];
        bb a = own, b = bb_shr(own, s), c = bb_shr(own, 2 * s), e = bb_shr(own, 3 * s), g = bb_shr(own, 4 * s);
        bb o = bb_or(bb_or(bb_or(opp, bb_shr(opp, s)), bb_or(bb_shr(opp, 2 * s), bb_shr(opp, 3 * s))), bb_shr(opp, 4 * s));
        bb s1 = bb_xor(bb_xor(a, b), c);
        bb c1 = bb_or(bb_or(bb_and(a, b), bb_and(a, c)), bb_and(b, c));
        bb s2 = bb_xor(e, g), c2 = bb_and(e, g);
        bb ones = bb_xor(s1, s2), c3 = bb_and(s1, s2);
        bb twos = bb_xor(bb_xor(c1, c2), c3);
        bb quad = bb_or(bb_or(bb_and(c1, c2), bb_and(c1, c3)), bb_and(c2, c3));
        bb live = bb_andnot(VALID[d], o);
        if (fives) {
            bb eq4 = bb_and(live, bb_andnot(bb_andnot(quad, ones), twos));
            for (int i = 0; i < 5; i++) f = bb_or(f, bb_shl(eq4, i * s));
        }
        if (fours) {
            bb eq3 = bb_and(live, bb_andnot(bb_and(ones, twos), quad));
            for (int i = 0; i < 5; i++) t4 = bb_or(t4, bb_shl(eq3, i * s));
        }
        if (threes) {
            // count == 2: twos && !ones && !quad
            bb eq2 = bb_and(live, bb_andnot(bb_andnot(twos, ones), quad));
            for (int i = 0; i < 5; i++) t3 = bb_or(t3, bb_shl(eq2, i * s));
        }
    }
    bb empty = bb_andnot(bb_andnot(ONBOARD, own), opp);
    if (fives) *fives = bb_and(f, empty);
    if (fours) *fours = bb_and(t4, empty);
    if (threes) *threes = bb_and(t3, empty);
}

static inline void scan(bb own, bb opp, bb *fives, bb *fours) {
    scan_all(own, opp, fives, fours, nullptr);
}
static inline bb five_points(bb own, bb opp) { bb f; scan(own, opp, &f, nullptr); return f; }
static inline bool has_five(bb own) {
    for (int d = 0; d < 4; d++) {
        int s = DIR[d];
        bb x = bb_and(VALID[d], own);
        for (int i = 1; i < 5; i++) x = bb_and(x, bb_shr(own, i * s));
        if (bb_any(x)) return true;
    }
    return false;
}
static inline bb map_bb(int s, bb x) {
    bb r = bb_zero();
    while (bb_any(x)) {
        int bit = bb_first(x);
        x.w[bit >> 6] &= x.w[bit >> 6] - 1;
        bb_set(&r, CELL_BIT[SYMT[s][BIT_CELL[bit]]]);
    }
    return r;
}

static std::string label(int cell) {
    char buf[8];
    snprintf(buf, sizeof buf, "%c%d", "ABCDEFGHIJKLMNO"[cell % SIZE], SIZE - cell / SIZE);
    return buf;
}

// ------------------------------------------------------------- VCF memo
struct memo_t { bb b, w; int8_t lo_true, hi_false; uint8_t used; };
static constexpr int MEMO_BITS = 22;
static std::vector<memo_t> memo(1u << MEMO_BITS);

static inline uint64_t pos_hash(bb b, bb w) {
    uint64_t h = 0x9E3779B97F4A7C15ULL;
    for (int i = 0; i < 4; i++) {
        h ^= b.w[i] + 0x632BE59BD9B4E019ULL + (h << 6) + (h >> 2);
        h ^= w.w[i] * 0xC2B2AE3D27D4EB4FULL + (h << 6) + (h >> 2);
    }
    h ^= h >> 31;
    h *= 0x94D049BB133111EBULL;
    return h ^ (h >> 29);
}

static int vcf(bb b, bb w, int k) {
    if (k <= 0) return 0;
    bb fb, quads;
    scan(b, w, &fb, &quads);
    if (bb_any(fb)) return 1;
    if (k == 1) return 0;
    memo_t *slot = &memo[pos_hash(b, w) & ((1u << MEMO_BITS) - 1)];
    int hit = slot->used && bb_eq(slot->b, b) && bb_eq(slot->w, w);
    if (hit) {
        if (slot->lo_true > 0 && slot->lo_true <= k) return 1;
        if (slot->hi_false >= k) return 0;
    }
    int result = 0;
    bb fw = five_points(w, b);
    if (bb_pop(fw) < 2) {
        bb cand = bb_any(fw) ? fw : quads;
        while (bb_any(cand) && !result) {
            int m = bb_first(cand);
            cand.w[m >> 6] &= cand.w[m >> 6] - 1;
            bb b2 = b; bb_set(&b2, m);
            if (bb_any(five_points(w, b2))) continue;
            bb f = five_points(b2, w);
            int n = bb_pop(f);
            if (n == 0) continue;
            if (n >= 2) { result = 1; break; }
            result = vcf(b2, bb_or(w, f), k - 1);
        }
    }
    hit = slot->used && bb_eq(slot->b, b) && bb_eq(slot->w, w);
    if (!hit) { slot->used = 1; slot->b = b; slot->w = w; slot->lo_true = 0; slot->hi_false = 0; }
    if (result) { if (slot->lo_true == 0 || k < slot->lo_true) slot->lo_true = (int8_t)k; }
    else if (k > slot->hi_false) slot->hi_false = (int8_t)k;
    return result;
}

static int vcf_min_k(bb b, bb w, int kmax) {
    if (!vcf(b, w, kmax)) return 0;
    // binary or linear upward search (kmax <= 12)
    for (int k = 1; k <= kmax; k++) {
        if (vcf(b, w, k)) return k;
    }
    return kmax;
}

static inline int vcf_after(bb b, bb w, int bit, int k) {
    if (k < 2) return 0;
    bb_set(&w, bit);
    return vcf(b, w, k);
}

// ------------------------------------------------------------- GKPC structs
struct Entry { uint8_t cell; uint32_t child; uint8_t sym; };
struct Tmpl {
    uint8_t move;
    std::vector<uint8_t> line;
    std::vector<Tmpl> subs;
};
struct Node {
    uint8_t tag = 1; // 1=M, 2=V, 3=W
    uint8_t bound = 1;
    uint8_t move = 0;
    std::vector<uint8_t> line;
    std::vector<Tmpl> defs;
    std::vector<Entry> x;
};

static void die(const char *fmt, ...) {
    va_list ap; va_start(ap, fmt);
    vfprintf(stderr, fmt, ap); fputc('\n', stderr);
    va_end(ap); exit(2);
}

// Parse state
static const uint8_t *gdata;
static size_t gdata_len, grpos;
static uint8_t rd_u8() { if (grpos >= gdata_len) die("E_TRUNCATED"); return gdata[grpos++]; }
static uint32_t rd_u32() { uint32_t v = 0; for (int i = 0; i < 4; i++) v |= (uint32_t)rd_u8() << (8 * i); return v; }
static uint8_t rd_cell() { uint8_t v = rd_u8(); if (v >= CELLS) die("E_CELL %d", v); return v; }
static uint64_t rd_varint() {
    uint64_t val = 0; int sh = 0, len = 0; uint8_t b;
    for (;;) { b = rd_u8(); len++; val |= (uint64_t)(b & 0x7F) << sh; if (!(b & 0x80)) break; sh += 7; if (len == 5) die("E_VARINT"); }
    return val;
}
static std::vector<uint8_t> rd_line() {
    uint8_t len = rd_u8(); if (len > MAX_LINE) die("E_LINELEN %d", len);
    std::vector<uint8_t> v(len); for (int i = 0; i < len; i++) v[i] = rd_cell(); return v;
}
static std::vector<Tmpl> rd_templates(int depth) {
    uint8_t n = rd_u8();
    if (n > MAX_DEFAULTS) die("E_DEFCOUNT %d", n);
    if (n && depth > MAX_DEF_DEPTH) die("E_DEFDEPTH");
    std::vector<Tmpl> res(n);
    for (int i = 0; i < n; i++) {
        res[i].move = rd_cell();
        res[i].line = rd_line();
        res[i].subs = rd_templates(depth + 1);
    }
    return res;
}

static int orig_vcf_cap, orig_root_sym;
static uint32_t orig_root_id;
static std::vector<uint8_t> orig_root_black, orig_root_white;
static std::vector<Node> orig_nodes;

static void parse_gkpc(const char *path) {
    FILE *fp = fopen(path, "rb");
    if (!fp) die("cannot open %s", path);
    fseek(fp, 0, SEEK_END); long sz = ftell(fp); fseek(fp, 0, SEEK_SET);
    std::vector<uint8_t> buf(sz);
    if (fread(buf.data(), 1, sz, fp) != (size_t)sz) die("read error");
    fclose(fp);
    gdata = buf.data(); gdata_len = buf.size(); grpos = 0;
    uint8_t magic[4]; for (int i = 0; i < 4; i++) magic[i] = rd_u8();
    if (memcmp(magic, "GKPC", 4) != 0) die("E_MAGIC");
    if (rd_u8() != 1 || rd_u8() != SIZE || rd_u8() != 0) die("bad header");
    orig_vcf_cap = rd_u8();
    uint32_t nc = rd_u32();
    orig_root_id = rd_u32();
    orig_root_sym = rd_u8();
    uint8_t nb = rd_u8(); orig_root_black.resize(nb); for (int i = 0; i < nb; i++) orig_root_black[i] = rd_cell();
    uint8_t nw = rd_u8(); orig_root_white.resize(nw); for (int i = 0; i < nw; i++) orig_root_white[i] = rd_cell();
    orig_nodes.resize(nc);
    for (uint32_t id = 0; id < nc; id++) {
        Node &n = orig_nodes[id];
        n.tag = rd_u8();
        n.bound = rd_u8();
        if (n.tag == 2) continue;
        if (n.tag == 1) n.move = rd_cell();
        n.line = rd_line();
        n.defs = rd_templates(1);
        int cnt = rd_u8();
        n.x.resize(cnt);
        for (int i = 0; i < cnt; i++) {
            n.x[i].cell = rd_cell();
            uint64_t ref = rd_varint();
            n.x[i].child = (uint32_t)(ref >> 3);
            n.x[i].sym = (uint8_t)(ref & 7);
        }
    }
    if (grpos != gdata_len) die("E_TRAILING");
}

// Serialize GKPC
static void wr_u8(std::vector<uint8_t> &o, uint8_t v) { o.push_back(v); }
static void wr_u32(std::vector<uint8_t> &o, uint32_t v) {
    for (int i = 0; i < 4; i++) o.push_back((uint8_t)(v >> (8 * i)));
}
static void wr_varint(std::vector<uint8_t> &o, uint64_t v) {
    do {
        uint8_t b = (uint8_t)(v & 0x7F);
        v >>= 7;
        if (v) b |= 0x80;
        o.push_back(b);
    } while (v);
}
static void wr_line(std::vector<uint8_t> &o, const std::vector<uint8_t> &l) {
    assert(l.size() <= MAX_LINE);
    wr_u8(o, (uint8_t)l.size());
    for (uint8_t c : l) wr_u8(o, c);
}
static void wr_templates(std::vector<uint8_t> &o, const std::vector<Tmpl> &ts) {
    assert(ts.size() <= MAX_DEFAULTS);
    wr_u8(o, (uint8_t)ts.size());
    for (const auto &t : ts) {
        wr_u8(o, t.move);
        wr_line(o, t.line);
        wr_templates(o, t.subs);
    }
}

// ------------------------------------------------------------- GKPC rules
static int g_vcf_cap = MAX_VCF_CAP;

static int line_eval(bb b, bb w, const uint8_t *line, int k, bb *rel) {
    *rel = bb_zero();
    for (int i = 0; i < k; i++) {
        int m = CELL_BIT[line[i]];
        if (bb_has(b, m) || bb_has(w, m)) return 0;
        bb fw, tw;
        scan(w, b, &fw, &tw);
        bb mm = bb_zero(); bb_set(&mm, m);
        if (bb_any(bb_andnot(fw, mm))) return 0;
        if (bb_has(five_points(b, w), m)) return 0;
        *rel = bb_or(bb_or(*rel, tw), mm);
        bb_set(&b, m);
        bb f = five_points(b, w);
        if (!bb_any(f)) return 0;
        if (bb_any(five_points(w, b))) return 0;
        if (i < k - 1) {
            if (bb_pop(f) != 1) return 0;
            *rel = bb_or(*rel, f);
            w = bb_or(w, f);
        } else {
            if (bb_pop(f) < 2) return 0;
            *rel = bb_or(*rel, f);
        }
    }
    return k;
}

static int default_ok(bb b, bb w, int wbit, const Tmpl &t, int budget) {
    int d = CELL_BIT[t.move];
    if (budget < 2 || d == wbit || bb_has(b, d) || bb_has(w, d)) return 0;
    bb_set(&w, wbit);
    if (bb_has(five_points(b, w), d)) return 1;
    bb_set(&b, d);
    if (bb_any(five_points(w, b))) return 0;
    int inner = budget - 2;
    bb rel = bb_zero();
    if (!t.line.empty()) {
        int k = line_eval(b, w, t.line.data(), (int)t.line.size(), &rel);
        if (!k || 2 * k + 2 > inner) return 0;
    }
    bb occ = bb_or(b, w), empty = bb_andnot(ONBOARD, occ);
    if (!bb_any(empty)) return 0;
    bb fb = five_points(b, w);
    int nfb = bb_pop(fb);
    int kmax = std::min(inner / 2, g_vcf_cap);
    while (bb_any(empty)) {
        int v = bb_first(empty);
        empty.w[v >> 6] &= empty.w[v >> 6] - 1;
        if (inner >= 2 && (nfb >= 2 || (nfb == 1 && !bb_has(fb, v)))) continue;
        if (!t.line.empty() && !bb_has(rel, v)) continue;
        if (vcf_after(b, w, v, kmax)) continue;
        int ok = 0;
        for (size_t i = 0; i < t.subs.size() && !ok; i++)
            ok = default_ok(b, w, v, t.subs[i], inner);
        if (!ok) return 0;
    }
    return 1;
}

// ------------------------------------------------------------- Output DAG
static std::vector<Node> out_nodes;
static std::unordered_map<uint64_t, uint32_t> clone_map;
static std::vector<bb> clone_b, clone_w;
static std::vector<uint8_t> clone_done;
static std::vector<uint8_t> clone_is_new; // solver-generated nodes

struct SolverFail {
    uint32_t out_id;
    uint32_t orig_id;
    int wcell;
    bb b, w;
};
static std::vector<SolverFail> g_fails;
static int g_max_depth = 5;
static int g_forced_left = 4;
static int g_max_branch = 8;
static int g_node_budget = 250000;
static int g_max_rounds = 8;
static int g_dfpn_nodes = 30000;
static int g_dfpn_ms = 4000;
static uint64_t g_graft_nodes = 0;
static uint64_t st_graft_hits = 0;
static bool g_fast_skip = false;
static bool g_no_quiet = false;
static bool g_attack_quiet = true;
static bool g_trace_fails = false;
static std::vector<int> g_force_cands; // CELL_BIT hints (e.g. from Rapfi)
static int g_patch_ms = 0;
static int g_quiet_ms = 0;
static bool g_in_repair = false;
static std::chrono::steady_clock::time_point g_patch_deadline;
static std::chrono::steady_clock::time_point g_quiet_deadline;
static uint64_t st_fast_skipped = 0;
static uint64_t st_clones = 0, st_patched = 0, st_vcf_patch = 0, st_m_patch = 0, st_new_nodes = 0, st_skipped_occ = 0, st_fails = 0;

static inline bool bb_lt(bb a, bb b) {
    for (int i = 0; i < 4; i++) {
        if (a.w[i] != b.w[i]) return a.w[i] < b.w[i];
    }
    return false;
}

static std::vector<std::pair<uint32_t, int>> clone_meta; // (orig_id, local_p0)

static uint32_t add_new_node(Node n) {
    uint32_t id = (uint32_t)out_nodes.size();
    out_nodes.push_back(std::move(n));
    clone_b.push_back(bb_zero());
    clone_w.push_back(bb_zero());
    clone_done.push_back(1);
    clone_is_new.push_back(1);
    clone_meta.push_back({UINT32_MAX, -1});
    st_new_nodes++;
    return id;
}

// ------------------------------------------------------------- Pass-line finder & GKPC VCT solver
// Find a valid forced-four pass line of length <= max_len from White-to-move (b, w).
static bool find_pass_line_dfs(bb b, bb w, int depth, int max_len,
                               std::vector<uint8_t> &cur, bb &rel_out,
                               std::vector<uint8_t> &best, bb &best_rel) {
    bb fw, tw;
    scan(w, b, &fw, &tw);
    int nfw = bb_pop(fw);
    if (nfw >= 2) return false;
    bb fb, quads;
    scan(b, w, &fb, &quads);
    bb cands = nfw == 1 ? fw : quads;
    // avoid immediate five-completing moves
    cands = bb_andnot(cands, fb);
    while (bb_any(cands)) {
        int m = bb_first(cands);
        cands.w[m >> 6] &= cands.w[m >> 6] - 1;
        bb b2 = b; bb_set(&b2, m);
        if (bb_any(five_points(w, b2))) continue;
        bb f = five_points(b2, w);
        int nf = bb_pop(f);
        if (nf == 0) continue;
        bb mm = bb_zero(); bb_set(&mm, m);
        bb next_rel = bb_or(bb_or(rel_out, tw), mm);
        cur.push_back((uint8_t)BIT_CELL[m]);
        if (nf >= 2) {
            best = cur;
            best_rel = bb_or(next_rel, f);
            cur.pop_back();
            return true;
        }
        if (depth + 1 < max_len) {
            bb next_rel2 = bb_or(next_rel, f);
            if (find_pass_line_dfs(b2, bb_or(w, f), depth + 1, max_len, cur, next_rel2, best, best_rel)) {
                cur.pop_back();
                return true;
            }
        }
        cur.pop_back();
    }
    return false;
}

static bool find_pass_line(bb b, bb w, int max_len, std::vector<uint8_t> &line_out, bb &rel_out) {
    // Iterative deepening by line length so we always get the shortest line!
    for (int len = 1; len <= max_len; len++) {
        std::vector<uint8_t> cur;
        bb rel = bb_zero();
        if (find_pass_line_dfs(b, w, 0, len, cur, rel, line_out, rel_out)) {
            return true;
        }
    }
    return false;
}

struct PosKey {
    bb b, w;
    bool operator==(const PosKey &o) const { return bb_eq(b, o.b) && bb_eq(w, o.w); }
};
struct PosHash {
    size_t operator()(const PosKey &k) const { return (size_t)pos_hash(k.b, k.w); }
};
static inline PosKey canon_d4(bb b, bb w) {
    PosKey best{b, w};
    for (int s = 1; s < 8; s++) {
        bb mb = map_bb(s, b);
        if (bb_lt(best.b, mb)) continue;
        if (bb_lt(mb, best.b)) { best = {mb, map_bb(s, w)}; continue; }
        bb mw = map_bb(s, w);
        if (bb_lt(mw, best.w)) best = {mb, mw};
    }
    return best;
}

static std::unordered_map<PosKey, uint32_t, PosHash> solve_win_memo;
static std::unordered_map<PosKey, int, PosHash> solve_fail_memo; // max depth that failed
static int solve_nodes_left = 0;

// Check if Black move `m` (already valid & empty, doesn't complete 5, doesn't leave White 5)
// immediately yields a pass line where `rem` is the list of uncovered relevant White replies.
static bool eval_black_move_line(bb b, bb w, int m, int line_max,
                                 std::vector<uint8_t> &line_out,
                                 std::vector<int> &rem_cells,
                                 int &min_bound_out,
                                 bool allow_no_line_if_forced = true) {
    bb b2 = b; bb_set(&b2, m);
    if (bb_any(five_points(w, b2))) return false;
    bb fb = five_points(b2, w);
    int nfb = bb_pop(fb);
    // Fast VCF check in move evaluation (avoid expensive k=12 thrashing during candidate scoring)
    int eval_vcf = std::min(g_vcf_cap, 10);
    if (allow_no_line_if_forced && nfb == 1) {
        line_out.clear();
        rem_cells.clear();
        int fbit = bb_first(fb);
        if (!vcf_after(b2, w, fbit, eval_vcf)) rem_cells.push_back(BIT_CELL[fbit]);
        min_bound_out = 3;
        return true;
    }
    bb rel = bb_zero();
    if (!find_pass_line(b2, w, line_max, line_out, rel)) return false;
    int k = (int)line_out.size();
    min_bound_out = 2 * k + 3; // M-move (1) + 2k+2 white budget
    bb occ = bb_or(b2, w);
    bb r = bb_andnot(rel, occ);
    rem_cells.clear();
    while (bb_any(r)) {
        int v = bb_first(r);
        r.w[v >> 6] &= r.w[v >> 6] - 1;
        if (nfb >= 2 || (nfb == 1 && !bb_has(fb, v))) continue; // IMM
        if (vcf_after(b2, w, v, eval_vcf)) continue; // VCF
        rem_cells.push_back(BIT_CELL[v]);
    }
    return true;
}

static uint32_t solve_black(bb b, bb w, int depth, int max_branch);

static uint32_t emit_m_from_line(int m_cell, const std::vector<uint8_t> &line,
                                 const std::vector<std::pair<int, uint32_t>> &children,
                                 int min_bound) {
    Node n;
    n.tag = 1;
    n.move = (uint8_t)m_cell;
    n.line = line;
    int bound = min_bound;
    // Wait: also ensure bound >= 2 * vcf_cap? No, vcf_after needs budget/2 >= k_used.
    // Using bound >= 2*g_vcf_cap + 1 guarantees EVERY vcf_after(k=g_vcf_cap) passes in the checker!
    if (bound < 2 * g_vcf_cap + 1) bound = 2 * g_vcf_cap + 1;
    for (auto &[wc, cid] : children) {
        n.x.push_back({(uint8_t)wc, cid, 0});
        int need = out_nodes[cid].bound + 2; // +1 for White reply, +1 for Black move
        if (need > bound) bound = need;
    }
    std::sort(n.x.begin(), n.x.end(), [](const Entry &a, const Entry &b) { return a.cell < b.cell; });
    if (bound > MAX_BOUND) return UINT32_MAX;
    n.bound = (uint8_t)bound;
    return add_new_node(std::move(n));
}

// Compute tight bound for an emitted M node by inspecting exact max vcf k needed!
static uint32_t emit_m_tight(bb b, bb w, int m_cell, const std::vector<uint8_t> &line,
                             const std::vector<std::pair<int, uint32_t>> &children) {
    bb b2 = b; bb_set(&b2, CELL_BIT[m_cell]);
    bb fb = five_points(b2, w);
    int nfb = bb_pop(fb);
    bb rel = bb_zero();
    if (!line.empty()) {
        int lk = line_eval(b2, w, line.data(), (int)line.size(), &rel);
        if (!lk) return UINT32_MAX;
    }
    int w_budget = 2;
    if (!line.empty()) w_budget = std::max(w_budget, 2 * (int)line.size() + 2);
    for (auto &[wc, cid] : children) {
        int need = out_nodes[cid].bound + 1;
        if (need > w_budget) w_budget = need;
    }
    // Check max vcf k actually needed for any empty uncovered reply
    bb occ = bb_or(b2, w);
    bb empty = bb_andnot(ONBOARD, occ);
    int max_k = 0;
    while (bb_any(empty)) {
        int v = bb_first(empty);
        empty.w[v >> 6] &= empty.w[v >> 6] - 1;
        int cell = BIT_CELL[v];
        bool is_x = false;
        for (auto &[wc, cid] : children) if (wc == cell) { is_x = true; break; }
        if (is_x) continue;
        if (nfb >= 2 || (nfb == 1 && !bb_has(fb, v))) continue; // IMM (needs w_budget >= 2)
        if (!line.empty() && !bb_has(rel, v)) continue; // NULL
        int k = vcf_min_k(b2, bb_or(w, ([&]{ bb t = bb_zero(); bb_set(&t, v); return t; })()), g_vcf_cap);
        if (k == 0) return UINT32_MAX;
        if (k > max_k) max_k = k;
    }
    if (2 * max_k > w_budget) w_budget = 2 * max_k;
    int bound = w_budget + 1;
    if (bound > MAX_BOUND) return UINT32_MAX;
    Node n;
    n.tag = 1;
    n.bound = (uint8_t)bound;
    n.move = (uint8_t)m_cell;
    n.line = line;
    for (auto &[wc, cid] : children) n.x.push_back({(uint8_t)wc, cid, 0});
    std::sort(n.x.begin(), n.x.end(), [](const Entry &a, const Entry &b) { return a.cell < b.cell; });
    return add_new_node(std::move(n));
}

// Compute tight bound for a root-level patched reply using orig_n's line (optional)
static uint32_t solve_black(bb b, bb w, int depth, int max_branch) {
    if (solve_nodes_left-- <= 0) return UINT32_MAX;
    PosKey key{b, w};
    auto it = solve_win_memo.find(key);
    if (it != solve_win_memo.end()) return it->second;
    auto fit = solve_fail_memo.find(key);
    if (fit != solve_fail_memo.end() && fit->second >= depth) return UINT32_MAX;

    bb fb, quads, threes;
    scan_all(b, w, &fb, &quads, &threes);
    if (bb_any(fb)) {
        Node n; n.tag = 1; n.bound = 1; n.move = (uint8_t)BIT_CELL[bb_first(fb)];
        uint32_t id = add_new_node(std::move(n));
        solve_win_memo[key] = id;
        return id;
    }
    bb fw, w_quads, w_threes;
    scan_all(w, b, &fw, &w_quads, &w_threes);
    int nfw = bb_pop(fw);
    if (nfw >= 2) { solve_fail_memo[key] = depth; return UINT32_MAX; }

    // Tier 1: VCF
    int vk = vcf_min_k(b, w, g_vcf_cap);
    if (vk > 0) {
        Node n; n.tag = 2; n.bound = (uint8_t)(2 * vk - 1);
        uint32_t id = add_new_node(std::move(n));
        solve_win_memo[key] = id;
        return id;
    }
    if (depth <= 0) { solve_fail_memo[key] = depth; return UINT32_MAX; }

    // If White threatens 5, Black must block fw!
    if (nfw == 1) {
        int m = bb_first(fw);
        std::vector<uint8_t> line;
        std::vector<int> rem;
        int mb = 0;
        if (eval_black_move_line(b, w, m, 5, line, rem, mb, true)) {
            if ((int)rem.size() <= max_branch) {
                std::vector<std::pair<int, uint32_t>> ch;
                bool ok = true;
                bb b2 = b; bb_set(&b2, m);
                for (int wc : rem) {
                    bb w2 = w; bb_set(&w2, CELL_BIT[wc]);
                    uint32_t cid = solve_black(b2, w2, depth - 1, max_branch);
                    if (cid == UINT32_MAX) { ok = false; break; }
                    ch.push_back({wc, cid});
                }
                if (ok) {
                    uint32_t id = emit_m_tight(b, w, BIT_CELL[m], line, ch);
                    if (id != UINT32_MAX) { solve_win_memo[key] = id; return id; }
                }
            }
        }
        solve_fail_memo[key] = depth;
        return UINT32_MAX;
    }

    // Gather candidate moves with instant pass-line evaluation
    struct Cand {
        int m;
        int score; // lower is better (fewer rem replies, shorter line)
        std::vector<uint8_t> line;
        std::vector<int> rem;
        bool is_four;
    };
    std::vector<Cand> cands;
    bb seen_m = bb_zero();
    bb pool = bb_or(bb_or(quads, threes), bb_or(w_quads, w_threes));
    while (bb_any(pool)) {
        int m = bb_first(pool);
        pool.w[m >> 6] &= pool.w[m >> 6] - 1;
        if (bb_has(seen_m, m)) continue;
        bb_set(&seen_m, m);
        Cand c; c.m = m; c.is_four = bb_has(quads, m);
        int mb = 0;
        if (!eval_black_move_line(b, w, m, 4, c.line, c.rem, mb, true)) continue;
        // Prefer 0-rem immediate wins, then small rem!
        if (c.rem.empty()) {
            uint32_t id = emit_m_tight(b, w, BIT_CELL[m], c.line, {});
            if (id != UINT32_MAX) { solve_win_memo[key] = id; return id; }
        }
        if ((int)c.rem.size() > max_branch) continue;
        c.score = (int)c.rem.size() * 100 + (c.is_four ? 10 : 0) + (int)c.line.size() * 5;
        cands.push_back(std::move(c));
    }
    std::sort(cands.begin(), cands.end(), [](const Cand &a, const Cand &b) { return a.score < b.score; });

    // First try fast immediate-ish moves (<= 16 best candidates, wider at shallow depth)
    int lim = std::min((int)cands.size(), depth >= 3 ? 18 : 12);
    for (int i = 0; i < lim; i++) {
        if (solve_nodes_left <= 0) break;
        const auto &c = cands[i];
        bb b2 = b; bb_set(&b2, c.m);
        std::vector<std::pair<int, uint32_t>> ch;
        bool ok = true;
        for (int wc : c.rem) {
            bb w2 = w; bb_set(&w2, CELL_BIT[wc]);
            // Note: don't consume depth on forcing four moves? No, cap depth to guarantee termination & speed.
            int nd = (c.is_four && depth > 1) ? depth - 1 : depth - 1;
            uint32_t cid = solve_black(b2, w2, nd, max_branch);
            if (cid == UINT32_MAX) { ok = false; break; }
            ch.push_back({wc, cid});
        }
        if (ok) {
            uint32_t id = emit_m_tight(b, w, BIT_CELL[c.m], c.line, ch);
            if (id != UINT32_MAX) { solve_win_memo[key] = id; return id; }
        }
    }
    solve_fail_memo[key] = depth;
    return UINT32_MAX;
}

// Fast sound GKPC-emitting VCT / pass-line solver with separate forced-block budget.
// Never decrements attack `depth` on forced single-five-point blocks (nfw == 1).
static uint32_t solve_black_v2(bb b, bb w, int depth, int forced_left, int max_branch, int &nleft) {
    if (nleft-- <= 0) return UINT32_MAX;
    if (g_patch_ms > 0 && (nleft & 63) == 0 && std::chrono::steady_clock::now() >= g_patch_deadline) {
        nleft = 0;
        return UINT32_MAX;
    }
    PosKey key{b, w};
    auto it = solve_win_memo.find(key);
    if (it != solve_win_memo.end()) return it->second;
    int score_key = depth * 8 + forced_left;
    PosKey ckey = canon_d4(b, w);
    auto fit = solve_fail_memo.find(ckey);
    if (fit != solve_fail_memo.end() && fit->second >= score_key) return UINT32_MAX;

    bb fb, quads, threes;
    scan_all(b, w, &fb, &quads, &threes);
    if (bb_any(fb)) {
        Node n; n.tag = 1; n.bound = 1; n.move = (uint8_t)BIT_CELL[bb_first(fb)];
        uint32_t id = add_new_node(std::move(n));
        solve_win_memo[key] = id;
        return id;
    }
    bb fw, w_quads, w_threes;
    scan_all(w, b, &fw, &w_quads, &w_threes);
    int nfw = bb_pop(fw);
    if (nfw >= 2) { solve_fail_memo[ckey] = score_key; return UINT32_MAX; }

    int vk = vcf_min_k(b, w, g_vcf_cap);
    if (vk > 0) {
        Node n; n.tag = 2; n.bound = (uint8_t)(2 * vk - 1);
        uint32_t id = add_new_node(std::move(n));
        solve_win_memo[key] = id;
        return id;
    }
    if (nfw == 1) {
        if (forced_left <= 0) { solve_fail_memo[ckey] = score_key; return UINT32_MAX; }
        int m = bb_first(fw);
        std::vector<uint8_t> line; std::vector<int> rem; int mb = 0;
        if (eval_black_move_line(b, w, m, 4, line, rem, mb, true)) {
            if ((int)rem.size() <= max_branch) {
                std::vector<std::pair<int, uint32_t>> ch; bool ok = true;
                bb b2 = b; bb_set(&b2, m);
                for (int wc : rem) {
                    bb w2 = w; bb_set(&w2, CELL_BIT[wc]);
                    uint32_t cid = solve_black_v2(b2, w2, depth, forced_left - 1, max_branch, nleft);
                    if (cid == UINT32_MAX) { ok = false; break; }
                    ch.push_back({wc, cid});
                }
                if (ok) {
                    uint32_t id = emit_m_tight(b, w, BIT_CELL[m], line, ch);
                    if (id != UINT32_MAX) { solve_win_memo[key] = id; return id; }
                }
            }
        }
        if (nleft > 0) solve_fail_memo[ckey] = score_key;
        return UINT32_MAX;
    }
    if (depth <= 0) { solve_fail_memo[ckey] = score_key; return UINT32_MAX; }

    struct Cand { int m, score; std::vector<uint8_t> line; std::vector<int> rem; bool is_four; };
    std::vector<Cand> cands;
    bb pool = bb_or(bb_or(quads, threes), bb_or(w_quads, w_threes));
    int lm = 3;
    while (bb_any(pool)) {
        int m = bb_first(pool); pool.w[m >> 6] &= pool.w[m >> 6] - 1;
        Cand c; c.m = m; c.is_four = bb_has(quads, m);
        int mb = 0;
        if (!eval_black_move_line(b, w, m, lm, c.line, c.rem, mb, true)) continue;
        if (c.rem.empty()) {
            uint32_t id = emit_m_tight(b, w, BIT_CELL[m], c.line, {});
            if (id != UINT32_MAX) { solve_win_memo[key] = id; return id; }
        }
        if ((int)c.rem.size() > max_branch) continue;
        c.score = (int)c.rem.size() * 100 + (c.is_four ? 20 : 0) + (int)c.line.size() * 5;
        cands.push_back(std::move(c));
    }
    std::sort(cands.begin(), cands.end(), [](const Cand &a, const Cand &b) { return a.score < b.score; });
    int lim = std::min((int)cands.size(), depth >= 3 ? 16 : 10);
    for (int i = 0; i < lim; i++) {
        if (nleft <= 0) break;
        const auto &c = cands[i];
        bb b2 = b; bb_set(&b2, c.m);
        std::vector<std::pair<int, uint32_t>> ch; bool ok = true;
        for (int wc : c.rem) {
            bb w2 = w; bb_set(&w2, CELL_BIT[wc]);
            uint32_t cid = solve_black_v2(b2, w2, depth - 1, forced_left, max_branch, nleft);
            if (cid == UINT32_MAX) { ok = false; break; }
            ch.push_back({wc, cid});
        }
        if (ok) {
            uint32_t id = emit_m_tight(b, w, BIT_CELL[c.m], c.line, ch);
            if (id != UINT32_MAX) { solve_win_memo[key] = id; return id; }
        }
    }
    // Never poison fail_memo if aborted by node budget / timeout!
    if (nleft > 0) solve_fail_memo[ckey] = score_key;
    return UINT32_MAX;
}

static uint32_t dfpn_solve_to_gkpc(bb b, bb w, uint64_t node_lim, int max_ms);

// Fast subtree grafting: replay an already-proven orig_nodes[orig_id] DAG onto (b, w)
// where b may contain an extra Black stone (e.g. quiet block mc) and w contains p0 + reply v.
// 100% strictly checked on occ/five/line/vcf_after/default_ok; falls back to solve/df-pn on collisions.
struct GraftKey {
    uint32_t orig_id;
    bb b, w;
    bool operator==(const GraftKey &o) const {
        return orig_id == o.orig_id && bb_eq(b, o.b) && bb_eq(w, o.w);
    }
};
struct GraftHash {
    size_t operator()(const GraftKey &k) const {
        uint64_t h = (uint64_t)k.orig_id * 0x9e3779b97f4a7c15ULL;
        for (int i = 0; i < 4; i++) {
            h ^= k.b.w[i] + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
            h ^= (k.w.w[i] * 0xbf58476d1ce4e5b9ULL) + (h << 6) + (h >> 2);
        }
        return (size_t)h;
    }
};
static std::unordered_map<GraftKey, uint32_t, GraftHash> graft_memo;
static std::unordered_map<GraftKey, uint8_t, GraftHash> graft_fail_memo;

static uint32_t graft_orig_subtree(uint32_t orig_id, bb b, bb w, int depth_left) {
    if (orig_id >= orig_nodes.size() || depth_left < 0) return UINT32_MAX;
    if (g_quiet_ms > 0 && std::chrono::steady_clock::now() >= g_quiet_deadline) return UINT32_MAX;
    if (g_graft_nodes > 12000) return UINT32_MAX;
    if (bb_any(five_points(w, b))) return UINT32_MAX;
    PosKey pk{b, w};
    if (auto it = solve_win_memo.find(pk); it != solve_win_memo.end()) return it->second;
    GraftKey gk{orig_id, b, w};
    if (auto it = graft_memo.find(gk); it != graft_memo.end()) return it->second;
    if (graft_fail_memo.count(gk)) return UINT32_MAX;
    g_graft_nodes++;

    const Node &on = orig_nodes[orig_id];
    if (on.tag == 2) {
        int vk = vcf_min_k(b, w, g_vcf_cap);
        if (vk > 0) {
            Node vn; vn.tag = 2; vn.bound = (uint8_t)(2 * vk - 1);
            uint32_t id = add_new_node(std::move(vn));
            solve_win_memo[pk] = id; graft_memo[gk] = id; st_graft_hits++;
            return id;
        }
        graft_fail_memo[gk] = 1;
        return UINT32_MAX;
    }
    if (on.tag != 1) return UINT32_MAX;
    int m_cell = on.move;
    int m = CELL_BIT[m_cell];
    if (bb_has(b, m) || bb_has(w, m)) {
        // Extra stone occupied orig's move: try quick VCF only (avoid deep recursion blowup)
        int vk = vcf_min_k(b, w, g_vcf_cap);
        if (vk > 0) {
            Node vn; vn.tag = 2; vn.bound = (uint8_t)(2 * vk - 1);
            uint32_t id = add_new_node(std::move(vn));
            solve_win_memo[pk] = id; graft_memo[gk] = id;
            return id;
        }
        graft_fail_memo[gk] = 1;
        return UINT32_MAX;
    }
    bb fb_pre = five_points(b, w);
    if (bb_has(fb_pre, m)) {
        Node wn; wn.tag = 1; wn.bound = 1; wn.move = (uint8_t)m_cell;
        uint32_t id = add_new_node(std::move(wn));
        solve_win_memo[pk] = id; graft_memo[gk] = id; st_graft_hits++;
        return id;
    }
    bb b2 = b; bb_set(&b2, m);
    if (bb_any(five_points(w, b2))) { graft_fail_memo[gk] = 1; return UINT32_MAX; }
    bb occ = bb_or(b2, w);
    if (!bb_any(bb_andnot(ONBOARD, occ))) { graft_fail_memo[gk] = 1; return UINT32_MAX; }

    bb rel = bb_zero();
    std::vector<uint8_t> cur_line = on.line;
    bool have_line = !cur_line.empty();
    int base_w_budget = (int)on.bound - 1;
    int min_wb = std::max(base_w_budget, 2);
    if (have_line) {
        int lk = line_eval(b2, w, cur_line.data(), (int)cur_line.size(), &rel);
        if (!lk) { cur_line.clear(); have_line = false; }
        else if (2 * lk + 2 > min_wb) min_wb = 2 * lk + 2;
    }
    bb fb = five_points(b2, w);
    int nfb = bb_pop(fb);
    int orig_kmax = std::min(base_w_budget / 2, g_vcf_cap);
    std::vector<Entry> new_x;
    new_x.reserve(on.x.size());
    size_t xi = 0;
    for (int cell = 0; cell < CELLS; cell++) {
        if (g_quiet_ms > 0 && std::chrono::steady_clock::now() >= g_quiet_deadline) { graft_fail_memo[gk] = 1; return UINT32_MAX; }
        int bit = CELL_BIT[cell];
        bool is_x = xi < on.x.size() && on.x[xi].cell == cell;
        if (bb_has(occ, bit)) { if (is_x) xi++; continue; }
        if (is_x) {
            Entry e = on.x[xi++];
            bb w2 = w; bb_set(&w2, bit);
            bb cb = map_bb(SYM_INV[e.sym], b2);
            bb cw = map_bb(SYM_INV[e.sym], w2);
            uint32_t cid = graft_orig_subtree(e.child, cb, cw, depth_left - 1);
            if (cid == UINT32_MAX) {
                int vk = vcf_min_k(b2, w2, g_vcf_cap);
                if (vk > 0) { if (2 * vk > min_wb) min_wb = 2 * vk; continue; }
                // Small fallback for a single collided reply!
                if (g_patch_ms > 0) {
                    auto d1 = std::chrono::steady_clock::now() + std::chrono::milliseconds(std::min(g_patch_ms, 80));
                    g_patch_deadline = (g_quiet_ms > 0 && g_quiet_deadline < d1) ? g_quiet_deadline : d1;
                }
                int nl = 8000;
                cid = solve_black_v2(b2, w2, 3, 4, 8, nl);
                if (cid == UINT32_MAX) { graft_fail_memo[gk] = 1; return UINT32_MAX; }
                e.sym = 0;
            }
            int need_wb = (int)out_nodes[cid].bound + 1;
            if (need_wb > min_wb) min_wb = need_wb;
            new_x.push_back({(uint8_t)cell, cid, e.sym});
            continue;
        }
        if (base_w_budget >= 2 && (nfb >= 2 || (nfb == 1 && !bb_has(fb, bit)))) continue;
        if (have_line && !bb_has(rel, bit)) continue;
        if (vcf_after(b2, w, bit, orig_kmax)) continue;
        bool def_ok = false;
        for (size_t i = 0; i < on.defs.size() && !def_ok; i++)
            def_ok = default_ok(b2, w, bit, on.defs[i], base_w_budget) != 0;
        if (def_ok) continue;
        bb w2 = w; bb_set(&w2, bit);
        int vk = vcf_min_k(b2, w2, g_vcf_cap);
        if (vk > 0) { if (2 * vk > min_wb) min_wb = 2 * vk; continue; }
        if (g_patch_ms > 0) {
            auto d1 = std::chrono::steady_clock::now() + std::chrono::milliseconds(std::min(g_patch_ms, 80));
            g_patch_deadline = (g_quiet_ms > 0 && g_quiet_deadline < d1) ? g_quiet_deadline : d1;
        }
        int nl = 8000;
        uint32_t cid = solve_black_v2(b2, w2, 3, 4, 8, nl);
        if (cid == UINT32_MAX) { graft_fail_memo[gk] = 1; return UINT32_MAX; }
        int need_wb = (int)out_nodes[cid].bound + 1;
        if (need_wb > min_wb) min_wb = need_wb;
        new_x.push_back({(uint8_t)cell, cid, 0});
    }
    int need_bound = min_wb + 1;
    if (need_bound > MAX_BOUND) { graft_fail_memo[gk] = 1; return UINT32_MAX; }
    Node res; res.tag = 1; res.bound = (uint8_t)need_bound; res.move = (uint8_t)m_cell;
    res.line = std::move(cur_line); res.defs = on.defs; res.x = std::move(new_x);
    uint32_t id = add_new_node(std::move(res));
    solve_win_memo[pk] = id; graft_memo[gk] = id; st_graft_hits++;
    return id;
}

// Emit a complete pure GKPC M(mc) node for a quiet/forced defensive move (e.g. N15, L12, J10)
// by solving ALL ~215 legal White replies v explicitly via solve_black_pos (with 1-ply recursive
// forced-block support when v creates a single White 5-point). 100% sound & general.
static uint32_t emit_quiet_block_node(bb b, bb w, int mc, int quiet_left, int max_fails_allowed = 0, uint32_t orig_hint = UINT32_MAX) {
    int m = CELL_BIT[mc];
    if (bb_has(b, m) || bb_has(w, m)) return UINT32_MAX;
    bb b2 = b; bb_set(&b2, m);
    if (bb_any(five_points(w, b2))) return UINT32_MAX;
    bb fb = five_points(b2, w);
    int nfb = bb_pop(fb);
    bb empty = bb_andnot(ONBOARD, bb_or(b2, w));
    if (!bb_any(empty)) return UINT32_MAX;
    std::vector<Entry> xs;
    int max_b = 3; // IMM check in strict checkers requires w_budget = bound - 1 >= 2!
    int fails = 0;
    // Fast fail: check replies creating a White 5-point FIRST (only 0-4 of them!)
    std::vector<int> ordered;
    while (bb_any(empty)) {
        int v = bb_first(empty); empty.w[v >> 6] &= empty.w[v >> 6] - 1;
        if (nfb >= 2 || (nfb == 1 && !bb_has(fb, v))) continue; // IMM
        ordered.push_back(v);
    }
    // Check fw/tw replies first, then White-3 / near-move replies, then distant cells!
    std::vector<int> first_q, mid_q, rest_q;
    bb near_mask = INFLUENCE[mc];
    for (int v : ordered) {
        bb w2 = w; bb_set(&w2, v);
        bb f2, t2, t3; scan_all(w2, b2, &f2, &t2, &t3);
        if (bb_any(f2) || bb_any(t2)) first_q.push_back(v);
        else if (bb_any(t3) || bb_has(near_mask, v)) mid_q.push_back(v);
        else rest_q.push_back(v);
    }
    auto handle_list = [&](const std::vector<int> &lst, int max_d_cap) -> bool {
        for (int v : lst) {
            if (g_quiet_ms > 0 && std::chrono::steady_clock::now() >= g_quiet_deadline) return false;
            bb w2 = w; bb_set(&w2, v);
            uint32_t cid = UINT32_MAX;
            bb fw = five_points(w2, b2);
            int nfw = bb_pop(fw);
            if (nfw >= 2) return false;
            if (nfw == 1) {
                if (quiet_left <= 0) return false;
                cid = emit_quiet_block_node(b2, w2, BIT_CELL[bb_first(fw)], quiet_left - 1, 0, orig_hint);
            } else {
                // Use tight per-reply budget first, reuse global solve_win_memo!
                PosKey key{b2, w2};
                auto it = solve_win_memo.find(key);
                if (it != solve_win_memo.end()) cid = it->second;
                else {
                    int vk = vcf_min_k(b2, w2, g_vcf_cap);
                    if (vk > 0) {
                        Node vn; vn.tag = 2; vn.bound = (uint8_t)(2 * vk - 1);
                        cid = add_new_node(std::move(vn));
                        solve_win_memo[key] = cid;
                    } else if (orig_hint != UINT32_MAX && g_in_repair) {
                        cid = graft_orig_subtree(orig_hint, b2, w2, 24);
                    }
                    if (cid == UINT32_MAX) {
                        // Refresh per-reply wall-clock deadline so quiet-block never stalls or falsely times out!
                        if (g_patch_ms > 0) {
                            auto d1 = std::chrono::steady_clock::now() + std::chrono::milliseconds(g_patch_ms);
                            g_patch_deadline = (g_quiet_ms > 0 && g_quiet_deadline < d1) ? g_quiet_deadline : d1;
                        }
                        for (int d = 1; d <= max_d_cap && cid == UINT32_MAX; d++) {
                            if (g_patch_ms > 0 && std::chrono::steady_clock::now() >= g_patch_deadline) break;
                            if (g_quiet_ms > 0 && std::chrono::steady_clock::now() >= g_quiet_deadline) return false;
                            int nl = (d <= 2) ? 4000 : (d <= 3 ? 12000 : 35000);
                            int mb = (d <= 2) ? 10 : 8;
                            cid = solve_black_v2(b2, w2, d, 4, mb, nl);
                        }
                        if (cid == UINT32_MAX && g_in_repair && !(g_quiet_ms > 0 && std::chrono::steady_clock::now() >= g_quiet_deadline)) {
                            int ms = std::max(1200, g_dfpn_ms / 2);
                            if (g_quiet_ms > 0) {
                                int rem_ms = (int)std::chrono::duration_cast<std::chrono::milliseconds>(g_quiet_deadline - std::chrono::steady_clock::now()).count();
                                if (rem_ms > 0) ms = std::min(ms, rem_ms);
                            }
                            cid = dfpn_solve_to_gkpc(b2, w2, (uint64_t)std::max(12000, g_dfpn_nodes / 2), ms);
                        }
                    }
                }
            }
            if (cid == UINT32_MAX) {
                if (++fails > max_fails_allowed) return false;
                continue;
            }
            int need = (int)out_nodes[cid].bound + 2;
            if (need > max_b) max_b = need;
            xs.push_back({(uint8_t)BIT_CELL[v], cid, 0});
        }
        return true;
    };
    if (!handle_list(first_q, 5)) return UINT32_MAX;
    if (!handle_list(mid_q, 5)) return UINT32_MAX;
    if (!handle_list(rest_q, 5)) return UINT32_MAX;
    if (fails > 0 || max_b > MAX_BOUND) return UINT32_MAX;
    std::sort(xs.begin(), xs.end(), [](const Entry &a, const Entry &b) { return a.cell < b.cell; });
    Node n; n.tag = 1; n.bound = (uint8_t)max_b; n.move = (uint8_t)mc; n.x = std::move(xs);
    return add_new_node(std::move(n));
}

// Try quiet/forced defensive block moves (fw if nfw==1, else tw/gap-3 cuts) at Black-to-move (b, w).
static uint32_t try_quiet_block_repair(bb b, bb w, uint32_t orig_hint = UINT32_MAX) {
    bb fw, tw; scan(w, b, &fw, &tw);
    int nfw = bb_pop(fw);
    if (nfw >= 2) return UINT32_MAX;
    bb cands = bb_zero();
    if (nfw == 1) {
        cands = fw;
    } else {
        cands = tw;
        // Also add empty cells inside any live White window with >= 2 stones that splits a 3-threat (like L12 between M13 and K11)
        for (int d = 0; d < 4; d++) {
            int s = DIR[d];
            bb a = w, b_ = bb_shr(w, s), c = bb_shr(w, 2*s), e = bb_shr(w, 3*s), g = bb_shr(w, 4*s);
            bb o = bb_or(bb_or(bb_or(b, bb_shr(b, s)), bb_or(bb_shr(b, 2*s), bb_shr(b, 3*s))), bb_shr(b, 4*s));
            bb s1 = bb_xor(bb_xor(a, b_), c);
            bb c1 = bb_or(bb_or(bb_and(a, b_), bb_and(a, c)), bb_and(b_, c));
            bb s2 = bb_xor(e, g), c2 = bb_and(e, g);
            bb ones = bb_xor(s1, s2), c3 = bb_and(s1, s2);
            bb twos = bb_xor(bb_xor(c1, c2), c3);
            bb quad = bb_or(bb_or(bb_and(c1, c2), bb_and(c1, c3)), bb_and(c2, c3));
            bb live = bb_andnot(VALID[d], o);
            bb ge2 = bb_and(live, bb_or(twos, quad));
            (void)ones;
            for (int i = 0; i < 5; i++) cands = bb_or(cands, bb_shl(ge2, i * s));
            if (g_in_repair && g_attack_quiet) {
                // Also add Black's own live >=2-stone windows (attacking quiet moves / double-threat builders)
                bb aw = b, bw = bb_shr(b, s), cw = bb_shr(b, 2*s), ew = bb_shr(b, 3*s), gw = bb_shr(b, 4*s);
                bb ow = bb_or(bb_or(bb_or(w, bb_shr(w, s)), bb_or(bb_shr(w, 2*s), bb_shr(w, 3*s))), bb_shr(w, 4*s));
                bb bs1 = bb_xor(bb_xor(aw, bw), cw);
                bb bc1 = bb_or(bb_or(bb_and(aw, bw), bb_and(aw, cw)), bb_and(bw, cw));
                bb bs2 = bb_xor(ew, gw), bc2 = bb_and(ew, gw);
                bb bc3 = bb_and(bs1, bs2);
                bb btwos = bb_xor(bb_xor(bc1, bc2), bc3);
                bb bquad = bb_or(bb_or(bb_and(bc1, bc2), bb_and(bc1, bc3)), bb_and(bc2, bc3));
                bb blive = bb_andnot(VALID[d], ow);
                bb bge2 = bb_and(blive, bb_or(btwos, bquad));
                for (int i = 0; i < 5; i++) cands = bb_or(cands, bb_shl(bge2, i * s));
            }
        }
        for (int fc : g_force_cands) bb_set(&cands, CELL_BIT[fc]);
        cands = bb_andnot(cands, bb_or(b, w));
    }
    // Sort candidates by dual-purpose threat score: minimize White threats, maximize Black threats!
    struct QC { int m, score; };
    std::vector<QC> qcs;
    bb tmp = cands;
    while (bb_any(tmp)) {
        int m = bb_first(tmp); tmp.w[m >> 6] &= tmp.w[m >> 6] - 1;
        bb b2 = b; bb_set(&b2, m);
        bb f2, t2; scan(w, b2, &f2, &t2);
        bb bf2, bt2;
        if (g_in_repair && g_attack_quiet) scan(b2, w, &bf2, &bt2);
        else { bf2 = bb_zero(); bt2 = bb_zero(); }
        int sc = bb_pop(f2) * 1000 + bb_pop(t2) * 10 - bb_pop(bf2) * 40 - bb_pop(bt2) * 5;
        for (int fc : g_force_cands) if (CELL_BIT[fc] == m) { sc -= 5000; break; }
        qcs.push_back({m, sc});
    }
    std::sort(qcs.begin(), qcs.end(), [](const QC &a, const QC &b) { return a.score < b.score; });
    int lim = std::min((int)qcs.size(), nfw == 1 ? 1 : (g_in_repair ? 16 : 6));
    int ql = (nfw == 1) ? 4 : 2;
    for (int i = 0; i < lim; i++) {
        if (g_quiet_ms > 0) g_quiet_deadline = std::chrono::steady_clock::now() + std::chrono::milliseconds(g_quiet_ms);
        g_graft_nodes = 0;
        if (graft_memo.size() > 200000) { graft_memo.clear(); graft_fail_memo.clear(); }
        uint32_t id = emit_quiet_block_node(b, w, BIT_CELL[qcs[i].m], ql, 0, orig_hint);
        if (id != UINT32_MAX) return id;
    }
    return UINT32_MAX;
}

static uint32_t solve_black_pos(bb b, bb w) {
    PosKey key{b, w};
    auto it = solve_win_memo.find(key);
    if (it != solve_win_memo.end()) return it->second;
    // Fast direct VCF first
    int vk = vcf_min_k(b, w, g_vcf_cap);
    if (vk > 0) {
        Node n; n.tag = 2; n.bound = (uint8_t)(2 * vk - 1);
        uint32_t id = add_new_node(std::move(n));
        solve_win_memo[key] = id;
        return id;
    }
    // Iterative deepening with separate forced-block budget!
    // Clear fail memo only if growing huge so cross-reply transpositions stay cached.
    if (solve_fail_memo.size() > 300000) solve_fail_memo.clear();
    if (g_patch_ms > 0) g_patch_deadline = std::chrono::steady_clock::now() + std::chrono::milliseconds(g_patch_ms);
    for (int d = 1; d <= g_max_depth; d++) {
        if (g_patch_ms > 0 && std::chrono::steady_clock::now() >= g_patch_deadline) break;
        int nleft = (d <= 2) ? 4000 : (d <= 3 ? 15000 : (d <= 4 ? 35000 : g_node_budget));
        int mb = (d <= 2) ? 10 : (d <= 3 ? 8 : g_max_branch);
        int fl = (d <= 2) ? 2 : g_forced_left;
        uint32_t id = solve_black_v2(b, w, d, fl, mb, nleft);
        if (id != UINT32_MAX) return id;
    }
    return UINT32_MAX;
}

// ------------------------------------------------------------- Embedded df-pn GKPC emitter
// Exact pass-line proof-number search (pn/dn) for stubborn ply 11-22 VCT positions
// (e.g. I12+H15 ply<=13 in 0.01s, K13+H15 ply<=11 in 0.04s).
// Whenever pn==0, emits pure tight-bound M/V GKPC nodes via emit_m_tight.
static constexpr uint32_t DFPN_INF = 1000000000u;
struct DfpnEntry {
    uint32_t pn, dn;
    int16_t best_m; // CELL_BIT index or -1
    uint8_t state;  // 0=open, 1=win(V/M), 2=lose
};
static uint64_t dfpn_nodes = 0;
static uint64_t dfpn_limit = 0;
static std::chrono::steady_clock::time_point dfpn_deadline;
static bool dfpn_timed_out = false;
static std::unordered_map<PosKey, DfpnEntry, PosHash> dfpn_tt;
static std::unordered_map<PosKey, int, PosHash> dfpn_win_m; // exact winning CELL_BIT
static std::unordered_map<PosKey, std::vector<uint8_t>, PosHash> dfpn_win_line;
static std::unordered_map<PosKey, std::vector<int>, PosHash> dfpn_win_rem;
static std::unordered_map<PosKey, uint8_t, PosHash> dfpn_in_stack;

struct DfpnCand {
    int m;
    std::vector<uint8_t> line;
    std::vector<int> rem;
    uint32_t pn, dn;
};

static DfpnEntry dfpn_probe(bb b, bb w) {
    PosKey k{b, w};
    auto it = dfpn_tt.find(k);
    if (it != dfpn_tt.end()) return it->second;
    return {1, 1, -1, 0};
}

static void dfpn_mid(bb b, bb w, uint32_t th_pn, uint32_t th_dn, int ply) {
    if (dfpn_timed_out || dfpn_nodes >= dfpn_limit) { dfpn_timed_out = true; return; }
    if ((dfpn_nodes & 127) == 0 && std::chrono::steady_clock::now() >= dfpn_deadline) { dfpn_timed_out = true; return; }
    dfpn_nodes++;
    PosKey k{b, w};
    auto pit = dfpn_tt.find(k);
    if (pit != dfpn_tt.end() && (pit->second.pn >= th_pn || pit->second.dn >= th_dn)) return;
    if (pit != dfpn_tt.end() && (pit->second.pn == 0 || pit->second.dn == 0)) return;
    if (ply > 24 || dfpn_in_stack.count(k)) {
        dfpn_tt[k] = {DFPN_INF, 0, -1, 2};
        return;
    }

    bb fb, q, t; scan_all(b, w, &fb, &q, &t);
    if (bb_any(fb)) { dfpn_tt[k] = {0, DFPN_INF, (int16_t)bb_first(fb), 1}; return; }
    bb fw, wq, wt; scan_all(w, b, &fw, &wq, &wt);
    int nfw = bb_pop(fw);
    if (nfw >= 2) { dfpn_tt[k] = {DFPN_INF, 0, -1, 2}; return; }
    if (vcf(b, w, g_vcf_cap)) { dfpn_tt[k] = {0, DFPN_INF, -2, 1}; return; }

    std::vector<DfpnCand> cands;
    if (nfw == 1) {
        int m = bb_first(fw);
        DfpnCand c; c.m = m;
        if (eval_black_move_line(b, w, m, 6, c.line, c.rem, (int&)c.pn, true) && c.rem.size() <= 14) {
            c.pn = 1; c.dn = 1;
            if (c.rem.empty()) {
                dfpn_tt[k] = {0, DFPN_INF, (int16_t)m, 1};
                dfpn_win_m[k] = m; dfpn_win_line[k] = std::move(c.line); dfpn_win_rem[k] = {};
                return;
            }
            cands.push_back(std::move(c));
        }
    } else {
        bb pool = bb_or(bb_or(q, t), bb_or(wq, wt));
        // Score candidates cheaply first: prioritize forcing fours & threes with fewest uncovered replies
        while (bb_any(pool)) {
            int m = bb_first(pool); pool.w[m >> 6] &= pool.w[m >> 6] - 1;
            DfpnCand c; c.m = m; int mb = 0;
            if (!eval_black_move_line(b, w, m, 6, c.line, c.rem, mb, true)) continue;
            if (c.rem.empty()) {
                dfpn_tt[k] = {0, DFPN_INF, (int16_t)m, 1};
                dfpn_win_m[k] = m; dfpn_win_line[k] = std::move(c.line); dfpn_win_rem[k] = {};
                return;
            }
            if ((int)c.rem.size() > 14) continue;
            c.pn = (uint32_t)std::max(1, (int)c.rem.size());
            c.dn = 1;
            cands.push_back(std::move(c));
        }
        std::sort(cands.begin(), cands.end(), [](const DfpnCand &a, const DfpnCand &b) {
            if (a.rem.size() != b.rem.size()) return a.rem.size() < b.rem.size();
            return a.line.size() < b.line.size();
        });
        if (cands.size() > 20) cands.resize(20);
    }
    if (cands.empty()) { dfpn_tt[k] = {DFPN_INF, 0, -1, 2}; return; }

    dfpn_in_stack[k] = 1;
    // Initialize AND-node stats from TT
    auto eval_and = [&](const DfpnCand &c, uint32_t &out_pn, uint32_t &out_dn, int &worst_wi) {
        bb b2 = b; bb_set(&b2, c.m);
        uint32_t spn = 0, mdn = DFPN_INF;
        worst_wi = 0; uint32_t max_wpn = 0;
        for (size_t i = 0; i < c.rem.size(); i++) {
            bb w2 = w; bb_set(&w2, CELL_BIT[c.rem[i]]);
            DfpnEntry e = dfpn_probe(b2, w2);
            spn = std::min(DFPN_INF, spn + e.pn);
            if (e.dn < mdn) mdn = e.dn;
            if (e.pn > 0 && e.pn >= max_wpn) { max_wpn = e.pn; worst_wi = (int)i; }
            if (e.dn == 0) { worst_wi = (int)i; spn = DFPN_INF; mdn = 0; break; }
        }
        out_pn = spn; out_dn = mdn;
    };

    for (;;) {
        if (dfpn_timed_out || dfpn_nodes >= dfpn_limit) { dfpn_timed_out = true; break; }
        uint32_t min_pn = DFPN_INF, sec_pn = DFPN_INF, sum_dn = 0;
        int best_ci = 0, best_wi = 0;
        for (size_t i = 0; i < cands.size(); i++) {
            int wi = 0; uint32_t cpn, cdn;
            eval_and(cands[i], cpn, cdn, wi);
            cands[i].pn = cpn; cands[i].dn = cdn;
            sum_dn = std::min(DFPN_INF, sum_dn + cdn);
            if (cpn < min_pn) { sec_pn = min_pn; min_pn = cpn; best_ci = (int)i; best_wi = wi; }
            else if (cpn < sec_pn) sec_pn = cpn;
            if (cpn == 0) break;
        }
        if (min_pn == 0) {
            DfpnCand &wc = cands[best_ci];
            dfpn_tt[k] = {0, DFPN_INF, (int16_t)wc.m, 1};
            dfpn_win_m[k] = wc.m; dfpn_win_line[k] = wc.line; dfpn_win_rem[k] = wc.rem;
            break;
        }
        uint32_t cur_dn = (min_pn >= DFPN_INF) ? 0 : sum_dn;
        dfpn_tt[k] = {min_pn, cur_dn, (int16_t)cands[best_ci].m, (uint8_t)(min_pn >= DFPN_INF ? 2 : 0)};
        if (min_pn >= th_pn || cur_dn >= th_dn) break;

        // Pick hardest unsolved White reply of best candidate and descend!
        DfpnCand &bc = cands[best_ci];
        bb b2 = b; bb_set(&b2, bc.m);
        bb w2 = w; bb_set(&w2, CELL_BIT[bc.rem[best_wi]]);
        DfpnEntry we = dfpn_probe(b2, w2);
        uint32_t and_th_pn = std::min(th_pn, (sec_pn >= DFPN_INF) ? DFPN_INF : sec_pn + 1);
        uint32_t rest_pn = (bc.pn >= we.pn) ? (bc.pn - we.pn) : 0;
        uint32_t child_th_pn = (and_th_pn >= DFPN_INF) ? DFPN_INF : (and_th_pn > rest_pn ? and_th_pn - rest_pn : 1);
        uint32_t child_th_dn = (th_dn >= DFPN_INF) ? DFPN_INF : std::max(1u, th_dn - (sum_dn - bc.dn));
        // Avoid infinite loop if child already exceeds threshold
        if (child_th_pn <= we.pn) child_th_pn = we.pn + 1;
        dfpn_mid(b2, w2, child_th_pn, child_th_dn, ply + 2);
    }
    dfpn_in_stack.erase(k);
}

static uint32_t dfpn_emit_gkpc(bb b, bb w, std::unordered_map<PosKey, uint32_t, PosHash> &emitted, int depth = 0) {
    if (depth > 30) return UINT32_MAX;
    PosKey k{b, w};
    if (auto it = emitted.find(k); it != emitted.end()) return it->second;
    if (auto wt = solve_win_memo.find(k); wt != solve_win_memo.end()) return wt->second;
    bb fb = five_points(b, w);
    if (bb_any(fb)) {
        Node n; n.tag = 1; n.bound = 1; n.move = (uint8_t)BIT_CELL[bb_first(fb)];
        uint32_t id = add_new_node(std::move(n));
        emitted[k] = id; solve_win_memo[k] = id; return id;
    }
    if (int vk = vcf_min_k(b, w, g_vcf_cap); vk > 0) {
        Node n; n.tag = 2; n.bound = (uint8_t)(2 * vk - 1);
        uint32_t id = add_new_node(std::move(n));
        emitted[k] = id; solve_win_memo[k] = id; return id;
    }
    auto mit = dfpn_win_m.find(k);
    if (mit == dfpn_win_m.end()) return UINT32_MAX;
    int m = mit->second;
    const auto &line = dfpn_win_line[k];
    const auto &rem = dfpn_win_rem[k];
    bb b2 = b; bb_set(&b2, m);
    std::vector<std::pair<int, uint32_t>> ch;
    for (int wc : rem) {
        bb w2 = w; bb_set(&w2, CELL_BIT[wc]);
        uint32_t cid = dfpn_emit_gkpc(b2, w2, emitted, depth + 2);
        if (cid == UINT32_MAX) return UINT32_MAX;
        ch.push_back({wc, cid});
    }
    uint32_t id = emit_m_tight(b, w, BIT_CELL[m], line, ch);
    if (id == UINT32_MAX) return UINT32_MAX;
    emitted[k] = id; solve_win_memo[k] = id;
    return id;
}

static uint32_t dfpn_solve_to_gkpc(bb b, bb w, uint64_t node_lim = 30000, int max_ms = 5000) {
    dfpn_nodes = 0; dfpn_limit = node_lim; dfpn_timed_out = false;
    dfpn_deadline = std::chrono::steady_clock::now() + std::chrono::milliseconds(max_ms);
    dfpn_tt.clear(); dfpn_win_m.clear(); dfpn_win_line.clear(); dfpn_win_rem.clear(); dfpn_in_stack.clear();
    dfpn_mid(b, w, DFPN_INF, DFPN_INF, 0);
    DfpnEntry root = dfpn_probe(b, w);
    if (root.pn != 0) return UINT32_MAX;
    std::unordered_map<PosKey, uint32_t, PosHash> emitted;
    return dfpn_emit_gkpc(b, w, emitted, 0);
}

static uint32_t try_patch_reply(uint32_t orig_id, bb b, bb w, int wcell, const Node &parent_orig) {
    (void)orig_id; (void)parent_orig;
    bb w2 = w; bb_set(&w2, CELL_BIT[wcell]);
    int vk = vcf_min_k(b, w2, g_vcf_cap);
    if (vk > 0) {
        Node n; n.tag = 2; n.bound = (uint8_t)(2 * vk - 1);
        st_vcf_patch++;
        return add_new_node(std::move(n));
    }
    uint32_t id = solve_black_pos(b, w2);
    if (id != UINT32_MAX) { st_m_patch++; return id; }
    // Forced single-five-point block fallback: when White's reply wcell creates a unique
    // five-point fw (e.g., L9 -> forced B:L10 in L13+O8), blocking fw is mandatory and often
    // immediately reveals a VCF on ~210 of White's next replies even with no pass line!
    if (!g_no_quiet) {
        bb fw = five_points(w2, b);
        if (bb_pop(fw) == 1) {
            auto old_qd = g_quiet_deadline;
            if (g_quiet_ms > 0) g_quiet_deadline = std::chrono::steady_clock::now() + std::chrono::milliseconds(g_quiet_ms);
            uint32_t qid = emit_quiet_block_node(b, w2, BIT_CELL[bb_first(fw)], 4, 0);
            g_quiet_deadline = old_qd;
            if (qid != UINT32_MAX) { st_m_patch++; return qid; }
        }
    }
    return UINT32_MAX;
}

// ------------------------------------------------------------- Clone & Patch DFS
static uint32_t get_or_create_clone(uint32_t orig_id, int local_p0, bb lb, bb lw) {
    uint64_t key = ((uint64_t)orig_id << 8) | (uint64_t)local_p0;
    auto it = clone_map.find(key);
    if (it != clone_map.end()) {
        uint32_t cid = it->second;
        if (!bb_eq(clone_b[cid], lb) || !bb_eq(clone_w[cid], lw)) {
            die("INTERNAL: clone board mismatch for orig=%u lp0=%d", orig_id, local_p0);
        }
        return cid;
    }
    uint32_t cid = (uint32_t)out_nodes.size();
    out_nodes.push_back(orig_nodes[orig_id]); // copy
    clone_b.push_back(lb);
    clone_w.push_back(lw);
    clone_done.push_back(0);
    clone_is_new.push_back(0);
    clone_map[key] = cid;
    st_clones++;
    return cid;
}

static void patch_white_part(uint32_t cid, uint32_t orig_id, int local_p0, bb b, bb w, int &min_w_budget) {
    Node &n = out_nodes[cid];
    const Node &orig_n = orig_nodes[orig_id];
    bb occ = bb_or(b, w);
    if (!bb_any(bb_andnot(ONBOARD, occ))) {
        fprintf(stderr, "FATAL: board full at orig=%u\n", orig_id);
        st_fails++;
        return;
    }
    if (bb_any(five_points(w, b))) {
        fprintf(stderr, "FATAL: white five-point at orig=%u lp0=%s\n", orig_id, label(local_p0).c_str());
        st_fails++;
        return;
    }
    bb rel = bb_zero();
    bool have_line = !n.line.empty();
    if (have_line) {
        int lk = line_eval(b, w, n.line.data(), (int)n.line.size(), &rel);
        if (!lk) {
            fprintf(stderr, "WARN: line_eval failed at orig=%u lp0=%s, clearing line\n", orig_id, label(local_p0).c_str());
            n.line.clear();
            have_line = false;
        } else {
            if (2 * lk + 2 > min_w_budget) min_w_budget = 2 * lk + 2;
        }
    }
    bb fb = five_points(b, w);
    int nfb = bb_pop(fb);
    // Keep original budget baseline for IMM/VCF checking, allow growing if needed.
    int base_w_budget = (n.tag == 1) ? (int)n.bound - 1 : (int)n.bound;
    int orig_kmax = std::min(base_w_budget / 2, g_vcf_cap);

    // Filter out explicit entries hitting occupied cells (i.e. local_p0), and remap children.
    std::vector<Entry> new_x;
    new_x.reserve(n.x.size() + 4);
    size_t xi = 0;
    for (int cell = 0; cell < CELLS; cell++) {
        int bit = CELL_BIT[cell];
        bool is_x = xi < n.x.size() && n.x[xi].cell == cell;
        if (bb_has(occ, bit)) {
            if (is_x) {
                if (!bb_has(w, bit)) die("E_NOTEMPTY on non-white cell %d at orig=%u", cell, orig_id);
                st_skipped_occ++;
                xi++;
            }
            continue;
        }
        bb w2 = w; bb_set(&w2, bit);
        if (is_x) {
            Entry e = n.x[xi++];
            int child_lp0 = SYMT[SYM_INV[e.sym]][local_p0];
            bb cb = map_bb(SYM_INV[e.sym], b);
            bb cw = map_bb(SYM_INV[e.sym], w2);
            uint32_t child_cid = get_or_create_clone(e.child, child_lp0, cb, cw);
            e.child = child_cid;
            new_x.push_back(e);
            continue;
        }
        if (base_w_budget >= 2 && (nfb >= 2 || (nfb == 1 && !bb_has(fb, bit)))) continue; // IMM
        if (have_line && !bb_has(rel, bit)) continue; // NULL
        if (vcf_after(b, w, bit, orig_kmax)) continue; // VCF (orig budget)
        bool def_ok = false;
        for (size_t i = 0; i < n.defs.size() && !def_ok; i++)
            def_ok = default_ok(b, w, bit, n.defs[i], base_w_budget) != 0;
        if (def_ok) continue;

        // Check VCF with full g_vcf_cap (only requires min_w_budget >= 2*k)
        int vk = vcf_min_k(b, w2, g_vcf_cap);
        if (vk > 0) {
            if (2 * vk > min_w_budget) min_w_budget = 2 * vk;
            st_vcf_patch++;
            continue;
        }

        // Uncovered! Patch this White reply with a newly solved Black-to-move node!
        uint32_t pchild = try_patch_reply(orig_id, b, w, cell, orig_n);
        if (pchild != UINT32_MAX) {
            st_patched++;
            new_x.push_back({(uint8_t)cell, pchild, 0});
        } else {
            st_fails++;
            g_fails.push_back({cid, orig_id, cell, b, w2});
        }
    }
    // Re-assign (out_nodes may have reallocated during add_new_node!)
    out_nodes[cid].x = std::move(new_x);
    if (min_w_budget < base_w_budget) min_w_budget = base_w_budget;
}

static void process_queue() {
    for (uint32_t cid = 0; cid < out_nodes.size(); cid++) {
        if (clone_done[cid]) continue;
        clone_done[cid] = 1;
        // Find orig_id & local_p0 via a parallel vector? Let's store them!
        // (handled below via clone_meta)
    }
}

static uint32_t get_or_create_clone_m(uint32_t orig_id, int local_p0, bb lb, bb lw) {
    uint64_t key = ((uint64_t)orig_id << 8) | (uint64_t)local_p0;
    auto it = clone_map.find(key);
    if (it != clone_map.end()) {
        uint32_t cid = it->second;
        if (!bb_eq(clone_b[cid], lb) || !bb_eq(clone_w[cid], lw))
            die("INTERNAL: clone board mismatch orig=%u lp0=%d", orig_id, local_p0);
        return cid;
    }
    uint32_t cid = (uint32_t)out_nodes.size();
    out_nodes.push_back(orig_nodes[orig_id]);
    clone_b.push_back(lb);
    clone_w.push_back(lw);
    clone_done.push_back(0);
    clone_is_new.push_back(0);
    clone_meta.push_back({orig_id, local_p0});
    clone_map[key] = cid;
    st_clones++;
    return cid;
}

static uint32_t add_new_node_m(Node n) {
    uint32_t id = (uint32_t)out_nodes.size();
    out_nodes.push_back(std::move(n));
    clone_b.push_back(bb_zero());
    clone_w.push_back(bb_zero());
    clone_done.push_back(1);
    clone_is_new.push_back(1);
    clone_meta.push_back({UINT32_MAX, -1});
    st_new_nodes++;
    return id;
}

int main(int argc, char **argv) {
    if (argc >= 2 && !strcmp(argv[1], "--solve-pos")) {
        init_tables();
        bb b = bb_zero(), w = bb_zero();
        int side = 0;
        for (int i = 2; i < argc; i++) {
            if (!strcmp(argv[i], "B:")) { side = 1; continue; }
            if (!strcmp(argv[i], "W:")) { side = 2; continue; }
            int col = argv[i][0] - 'A', row = 15 - atoi(argv[i] + 1);
            int cell = row * 15 + col;
            if (side == 1) bb_set(&b, CELL_BIT[cell]);
            else if (side == 2) bb_set(&w, CELL_BIT[cell]);
        }
        auto ts = std::chrono::steady_clock::now();
        uint32_t id = dfpn_solve_to_gkpc(b, w, 100000, 10000);
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - ts).count();
        if (id != UINT32_MAX) printf("DFPN_GKPC OK nodes=%llu time=%.3fs out_nodes=%zu root_bound=%d mv=%s\n", (unsigned long long)dfpn_nodes, dt, out_nodes.size(), out_nodes[id].bound, out_nodes[id].tag==1 ? label(out_nodes[id].move).c_str() : "VCF");
        else printf("DFPN_GKPC FAIL nodes=%llu time=%.3fs\n", (unsigned long long)dfpn_nodes, dt);
        return id != UINT32_MAX ? 0 : 1;
    }
    if (argc < 4) {
        fprintf(stderr, "usage: gkpc_patch IN.gkpc EXTRA_WHITE_CELL OUT.gkpc [--dump-fails PATH] [--max-depth D] [--node-budget B]\n");
        return 2;
    }
    const char *in_path = argv[1];
    int p0 = atoi(argv[2]);
    const char *out_path = argv[3];
    const char *dump_path = nullptr;
    for (int i = 4; i < argc; i++) {
        if (!strcmp(argv[i], "--dump-fails") && i + 1 < argc) dump_path = argv[++i];
        else if (!strcmp(argv[i], "--max-depth") && i + 1 < argc) g_max_depth = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--forced-left") && i + 1 < argc) g_forced_left = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--max-branch") && i + 1 < argc) g_max_branch = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--node-budget") && i + 1 < argc) g_node_budget = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--fast-skip")) g_fast_skip = true;
        else if (!strcmp(argv[i], "--no-quiet")) g_no_quiet = true;
        else if (!strcmp(argv[i], "--patch-ms") && i + 1 < argc) g_patch_ms = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--quiet-ms") && i + 1 < argc) g_quiet_ms = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--max-rounds") && i + 1 < argc) g_max_rounds = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--dfpn-nodes") && i + 1 < argc) g_dfpn_nodes = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--dfpn-ms") && i + 1 < argc) g_dfpn_ms = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--no-attack-quiet")) g_attack_quiet = false;
        else if (!strcmp(argv[i], "--trace-fails")) g_trace_fails = true;
        else if (!strcmp(argv[i], "--force-cands") && i + 1 < argc) {
            std::string s = argv[++i];
            size_t pos = 0;
            while (pos < s.size()) {
                size_t cm = s.find(',', pos);
                std::string tok = s.substr(pos, cm == std::string::npos ? s.size() - pos : cm - pos);
                if (tok.size() >= 2) {
                    int col = tok[0] - 'A', row = 15 - atoi(tok.c_str() + 1);
                    if (col >= 0 && col < 15 && row >= 0 && row < 15)
                        g_force_cands.push_back(row * 15 + col);
                }
                if (cm == std::string::npos) break;
                pos = cm + 1;
            }
        }
    }
    auto t0 = std::chrono::steady_clock::now();
    init_tables();
    parse_gkpc(in_path);

    bb rb = bb_zero(), rw = bb_zero();
    for (uint8_t c : orig_root_black) bb_set(&rb, CELL_BIT[c]);
    for (uint8_t c : orig_root_white) bb_set(&rw, CELL_BIT[c]);
    int eb = CELL_BIT[p0];
    if (bb_has(rb, eb) || bb_has(rw, eb)) die("extra_white %d occupied", p0);
    bb_set(&rw, eb);
    int root_lp0 = SYMT[SYM_INV[orig_root_sym]][p0];
    bb root_lb = map_bb(SYM_INV[orig_root_sym], rb);
    bb root_lw = map_bb(SYM_INV[orig_root_sym], rw);

    uint32_t new_root_id = get_or_create_clone_m(orig_root_id, root_lp0, root_lb, root_lw);
    std::vector<int> min_w_budgets;

    // Iterative BFS over cloned original nodes (never holds stale references across reallocs!)
    for (uint32_t cid = 0; cid < out_nodes.size(); cid++) {
        if (clone_done[cid]) continue;
        clone_done[cid] = 1;
        uint32_t orig_id = clone_meta[cid].first;
        int local_p0 = clone_meta[cid].second;
        bb b = clone_b[cid], w = clone_w[cid];
        uint8_t tag = out_nodes[cid].tag;
        uint8_t bound = out_nodes[cid].bound;

        if (tag == 2) {
            int k = std::min((bound + 1) / 2, g_vcf_cap);
            if (!vcf(b, w, k)) {
                int vk = vcf_min_k(b, w, g_vcf_cap);
                if (vk > 0) out_nodes[cid].bound = (uint8_t)(2 * vk - 1);
                else {
                    // replace V node with solved M tree (using solve_black_pos to preserve memo & respect forced_left!)
                    uint32_t sid = solve_black_pos(b, w);
                    if (sid != UINT32_MAX) { out_nodes[cid] = out_nodes[sid]; st_patched++; }
                    else { st_fails++; g_fails.push_back({cid, orig_id, -1, b, w}); }
                }
            }
            continue;
        }
        if (tag == 1) {
            int m_cell = out_nodes[cid].move;
            int m = CELL_BIT[m_cell];
            if (bb_has(b, m) || bb_has(w, m)) {
                uint32_t sid = solve_black_pos(b, w);
                if (sid != UINT32_MAX) { out_nodes[cid] = out_nodes[sid]; st_patched++; }
                else { out_nodes[cid].x.clear(); st_fails++; g_fails.push_back({cid, orig_id, -2, b, w}); }
                continue;
            }
            if (bb_has(five_points(b, w), m)) {
                out_nodes[cid].line.clear();
                out_nodes[cid].defs.clear();
                out_nodes[cid].x.clear();
                continue;
            }
            bb_set(&b, m);
            if (bb_any(five_points(w, b))) {
                // Original move didn't block White's five-point (caused by extra p0'): re-solve node!
                uint32_t sid = solve_black_pos(clone_b[cid], w);
                if (sid != UINT32_MAX) { out_nodes[cid] = out_nodes[sid]; st_patched++; }
                else { out_nodes[cid].x.clear(); st_fails++; g_fails.push_back({cid, orig_id, -4, clone_b[cid], w}); }
                continue;
            }
        }

        // Inline white_part using get_or_create_clone_m & add_new_node_m
        const Node orig_n = orig_nodes[orig_id];
        bb occ = bb_or(b, w);
        if (!bb_any(bb_andnot(ONBOARD, occ))) { out_nodes[cid].x.clear(); st_fails++; g_fails.push_back({cid, orig_id, -3, b, w}); continue; }
        if (bb_any(five_points(w, b))) { out_nodes[cid].x.clear(); st_fails++; g_fails.push_back({cid, orig_id, -4, b, w}); continue; }
        bb rel = bb_zero();
        std::vector<uint8_t> cur_line = out_nodes[cid].line;
        bool have_line = !cur_line.empty();
        int base_w_budget = (tag == 1) ? (int)bound - 1 : (int)bound;
        int min_wb = base_w_budget;
        if (have_line) {
            int lk = line_eval(b, w, cur_line.data(), (int)cur_line.size(), &rel);
            if (!lk) {
                cur_line.clear();
                out_nodes[cid].line.clear();
                have_line = false;
            } else if (2 * lk + 2 > min_wb) {
                min_wb = 2 * lk + 2;
            }
        }
        bb fb = five_points(b, w);
        int nfb = bb_pop(fb);
        int orig_kmax = std::min(base_w_budget / 2, g_vcf_cap);
        std::vector<Entry> old_x = out_nodes[cid].x;
        std::vector<Tmpl> old_defs = out_nodes[cid].defs;
        // Fast-skip optimization: if --fast-skip is enabled and local_p0 shares NO 5-window
        // with ANY existing stone (other than itself) AND is not in line/move/defs/x, skip
        // expensive vcf_after/default_ok checks on this node! Always verified independently by C+Rust.
        if (g_fast_skip && have_line == !orig_n.line.empty() && !bb_any(five_points(w, b))) {
            bb w_no_p0 = w;
            w_no_p0.w[CELL_BIT[local_p0] >> 6] &= ~(1ULL << (CELL_BIT[local_p0] & 63));
            bb others = bb_or(b, w_no_p0);
            bool touched = bb_any(bb_and(INFLUENCE[local_p0], others));
            if (!touched) {
                for (uint8_t lc : cur_line) if (bb_has(INFLUENCE[local_p0], CELL_BIT[lc])) { touched = true; break; }
            }
            if (!touched && !old_defs.empty()) {
                // Recursively check ALL template moves and line cells against INFLUENCE[local_p0]!
                auto tmpl_touches = [&](auto &&self, const Tmpl &t) -> bool {
                    if (bb_has(INFLUENCE[local_p0], CELL_BIT[t.move])) return true;
                    for (uint8_t lc : t.line) if (bb_has(INFLUENCE[local_p0], CELL_BIT[lc])) return true;
                    for (const auto &s : t.subs) if (self(self, s)) return true;
                    return false;
                };
                for (const auto &dt : old_defs) {
                    if (tmpl_touches(tmpl_touches, dt)) { touched = true; break; }
                }
            }
            if (!touched) {
                // Only skip replies OUTSIDE INFLUENCE[local_p0]; ALWAYS check replies inside INFLUENCE[local_p0]!
                std::vector<Entry> new_x;
                new_x.reserve(old_x.size() + 2);
                bb occ_now = bb_or(b, w);
                size_t xi_f = 0;
                for (int cell = 0; cell < CELLS; cell++) {
                    int bit = CELL_BIT[cell];
                    bool is_x = xi_f < old_x.size() && old_x[xi_f].cell == cell;
                    if (bb_has(occ_now, bit)) {
                        if (is_x) {
                            if (!bb_has(w, bit)) die("E_NOTEMPTY cell=%d orig=%u", cell, orig_id);
                            st_skipped_occ++;
                            xi_f++;
                        }
                        continue;
                    }
                    if (is_x) {
                        Entry e = old_x[xi_f++];
                        int child_lp0 = SYMT[SYM_INV[e.sym]][local_p0];
                        bb cb = map_bb(SYM_INV[e.sym], b);
                        bb cw = map_bb(SYM_INV[e.sym], ([&]{ bb z = w; bb_set(&z, bit); return z; })());
                        e.child = get_or_create_clone_m(e.child, child_lp0, cb, cw);
                        new_x.push_back(e);
                        continue;
                    }
                    if (!bb_has(INFLUENCE[local_p0], bit)) continue;
                    // Reply `cell` is inside INFLUENCE[local_p0] -> verify it strictly!
                    if (base_w_budget >= 2 && (nfb >= 2 || (nfb == 1 && !bb_has(fb, bit)))) continue;
                    if (have_line && !bb_has(rel, bit)) continue;
                    if (vcf_after(b, w, bit, orig_kmax)) continue;
                    bool def_ok = false;
                    for (size_t i = 0; i < old_defs.size() && !def_ok; i++)
                        def_ok = default_ok(b, w, bit, old_defs[i], base_w_budget) != 0;
                    if (def_ok) continue;
                    bb w2 = w; bb_set(&w2, bit);
                    int vk = vcf_min_k(b, w2, g_vcf_cap);
                    if (vk > 0) { if (2 * vk > min_wb) min_wb = 2 * vk; st_vcf_patch++; continue; }
                    uint32_t pchild = try_patch_reply(orig_id, b, w, cell, orig_n);
                    if (pchild != UINT32_MAX) { st_patched++; new_x.push_back({(uint8_t)cell, pchild, 0}); }
                    else { st_fails++; g_fails.push_back({cid, orig_id, cell, b, w2}); }
                }
                out_nodes[cid].x = std::move(new_x);
                int need_bound = (tag == 1) ? min_wb + 1 : min_wb;
                if (need_bound > out_nodes[cid].bound) out_nodes[cid].bound = (uint8_t)std::min(need_bound, MAX_BOUND);
                st_fast_skipped++;
                continue;
            }
        }
        std::vector<Entry> new_x;
        new_x.reserve(old_x.size() + 4);
        size_t xi = 0;
        for (int cell = 0; cell < CELLS; cell++) {
            int bit = CELL_BIT[cell];
            bool is_x = xi < old_x.size() && old_x[xi].cell == cell;
            if (bb_has(occ, bit)) {
                if (is_x) {
                    if (!bb_has(w, bit)) die("E_NOTEMPTY cell=%d orig=%u", cell, orig_id);
                    st_skipped_occ++;
                    xi++;
                }
                continue;
            }
            bb w2 = w; bb_set(&w2, bit);
            if (is_x) {
                Entry e = old_x[xi++];
                int child_lp0 = SYMT[SYM_INV[e.sym]][local_p0];
                bb cb = map_bb(SYM_INV[e.sym], b);
                bb cw = map_bb(SYM_INV[e.sym], w2);
                uint32_t child_cid = get_or_create_clone_m(e.child, child_lp0, cb, cw);
                e.child = child_cid;
                new_x.push_back(e);
                continue;
            }
            if (base_w_budget >= 2 && (nfb >= 2 || (nfb == 1 && !bb_has(fb, bit)))) continue;
            if (have_line && !bb_has(rel, bit)) continue;
            if (vcf_after(b, w, bit, orig_kmax)) continue;
            bool def_ok = false;
            for (size_t i = 0; i < old_defs.size() && !def_ok; i++)
                def_ok = default_ok(b, w, bit, old_defs[i], base_w_budget) != 0;
            if (def_ok) continue;

            // Try VCF(12) first (requires min_wb >= 2*k)
            int vk = vcf_min_k(b, w2, g_vcf_cap);
            if (vk > 0) {
                if (2 * vk > min_wb) min_wb = 2 * vk;
                st_vcf_patch++;
                continue;
            }
            // Wait: if min_wb grew above base_w_budget, we can also retry default_ok with larger budget?
            // Actually default_ok only uses larger inner budget for its recursive VCF. Safer to just patch via M/V!
            uint32_t pchild = try_patch_reply(orig_id, b, w, cell, orig_n);
            if (pchild != UINT32_MAX) {
                // Note: add_new_node_m isn't called inside solve_black — add_new_node already pushed to out_nodes!
                // Ensure clone_meta/clone_done match size (already synced in add_new_node!).
                st_patched++;
                new_x.push_back({(uint8_t)cell, pchild, 0});
            } else {
                st_fails++;
                g_fails.push_back({cid, orig_id, cell, b, w2});
            }
        }
        out_nodes[cid].x = std::move(new_x);
        int need_bound = (tag == 1) ? min_wb + 1 : min_wb;
        if (need_bound > out_nodes[cid].bound) out_nodes[cid].bound = (uint8_t)std::min(need_bound, MAX_BOUND);
    }

    // Parent-backtracking repair pass: if any node failed (e.g., nfw>=2 or deep edge threat),
    // try re-solving its parent/ancestor from clone_b[p], clone_w[p] to block the threat earlier!
    auto compute_reach = [&]() {
        std::vector<uint8_t> r(out_nodes.size(), 0);
        std::vector<uint32_t> stk = {new_root_id};
        r[new_root_id] = 1;
        while (!stk.empty()) {
            uint32_t u = stk.back(); stk.pop_back();
            for (const auto &e : out_nodes[u].x) {
                if (e.child < r.size() && !r[e.child]) { r[e.child] = 1; stk.push_back(e.child); }
            }
        }
        return r;
    };
    if (!g_fails.empty()) {
        for (int round = 0; round < g_max_rounds; round++) {
            auto reach = compute_reach();
            std::vector<uint8_t> is_fail(out_nodes.size(), 0);
            std::vector<SolverFail> live_fails;
            for (const auto &f : g_fails) {
                if (f.out_id < reach.size() && reach[f.out_id]) {
                    is_fail[f.out_id] = 1;
                    live_fails.push_back(f);
                }
            }
            g_fails = std::move(live_fails);
            if (g_fails.empty()) { st_fails = 0; break; }
            // Build reverse edges for reachable nodes
            std::vector<std::vector<uint32_t>> parents(out_nodes.size());
            for (uint32_t u = 0; u < out_nodes.size(); u++) {
                if (!reach[u]) continue;
                for (const auto &e : out_nodes[u].x) {
                    if (is_fail[e.child]) parents[e.child].push_back(u);
                }
            }
            // Collect nodes to re-solve: try failed M-nodes first, then their parents;
            // if a round made 0 progress, expand targets one ply higher (grandparents, etc.)!
            // Build full reverse edges for reachable nodes on demand.
            std::vector<std::vector<uint32_t>> all_parents(out_nodes.size());
            for (uint32_t u = 0; u < out_nodes.size(); u++) {
                if (!reach[u]) continue;
                for (const auto &e : out_nodes[u].x) all_parents[e.child].push_back(u);
            }
            static std::vector<uint32_t> frontier;
            if (frontier.empty()) {
                frontier.clear();
                std::vector<uint8_t> seen_f(out_nodes.size(), 0);
                for (const auto &f : g_fails) {
                    if (!seen_f[f.out_id]) { seen_f[f.out_id] = 1; frontier.push_back(f.out_id); }
                    for (uint32_t p : parents[f.out_id])
                        if (!seen_f[p]) { seen_f[p] = 1; frontier.push_back(p); }
                }
            }
            std::vector<uint32_t> targets;
            std::vector<uint8_t> queued(out_nodes.size(), 0);
            auto add_t = [&](uint32_t id) {
                if (id < out_nodes.size() && !queued[id] && !clone_is_new[id] && out_nodes[id].tag == 1) {
                    queued[id] = 1; targets.push_back(id);
                }
            };
            for (uint32_t id : frontier) add_t(id);
            // Boost solver slightly for targeted parent repair (extra boost when frontier is tiny!)
            int old_d = g_max_depth, old_b = g_node_budget, old_fl = g_forced_left, old_pms = g_patch_ms;
            bool old_ir = g_in_repair;
            g_max_depth = std::max(g_max_depth, targets.size() <= 20 ? 6 : 5);
            g_forced_left = std::max(g_forced_left, targets.size() <= 20 ? 6 : 5);
            g_node_budget = std::max(g_node_budget, targets.size() <= 20 ? 150000 : 80000);
            if (old_pms > 0 && targets.size() <= 20) g_patch_ms = old_pms * 3;
            g_in_repair = (targets.size() <= 30);
            uint32_t fixed_cnt = 0;
            std::vector<uint8_t> repaired(out_nodes.size(), 0);
            for (uint32_t tid : targets) {
                if (tid == new_root_id) continue;
                uint32_t sid = solve_black_pos(clone_b[tid], clone_w[tid]);
                if (sid == UINT32_MAX && targets.size() <= 40) sid = dfpn_solve_to_gkpc(clone_b[tid], clone_w[tid], targets.size() <= 20 ? g_dfpn_nodes : std::min(g_dfpn_nodes, 10000), targets.size() <= 20 ? g_dfpn_ms : std::min(g_dfpn_ms, 1500));
                if (sid == UINT32_MAX && !g_no_quiet) sid = try_quiet_block_repair(clone_b[tid], clone_w[tid], clone_meta[tid].first);
                if (sid != UINT32_MAX) {
                    out_nodes[tid] = out_nodes[sid];
                    repaired[tid] = 1;
                    fixed_cnt++;
                    st_patched++;
                }
            }
            // Direct leaf-fail rescue: try df-pn + quiet-block directly on remaining f.b, f.w when few fails remain!
            std::vector<SolverFail> kept;
            for (const auto &f : g_fails) {
                if (repaired[f.out_id]) continue;
                bool rescued = false;
                if (g_in_repair && g_fails.size() <= 20 && f.wcell >= 0 && !g_no_quiet && out_nodes[f.out_id].tag == 1) {
                    uint32_t sid = dfpn_solve_to_gkpc(f.b, f.w, g_dfpn_nodes, g_dfpn_ms);
                    if (sid == UINT32_MAX) sid = try_quiet_block_repair(f.b, f.w, f.orig_id);
                    if (sid != UINT32_MAX) {
                        auto &xs = out_nodes[f.out_id].x;
                        xs.push_back({(uint8_t)f.wcell, sid, 0});
                        std::sort(xs.begin(), xs.end(), [](const Entry &a, const Entry &b) { return a.cell < b.cell; });
                        fixed_cnt++; st_patched++; rescued = true;
                    }
                }
                if (!rescued) kept.push_back(f);
            }
            g_max_depth = old_d; g_node_budget = old_b; g_forced_left = old_fl; g_patch_ms = old_pms; g_in_repair = old_ir;
            g_fails = std::move(kept);
            printf("  [repair round %d] targets=%zu fixed=%u remaining_fails=%zu\n",
                   round + 1, targets.size(), fixed_cnt, g_fails.size());
            fflush(stdout);
            if (fixed_cnt == 0) {
                // Walk frontier one ply higher (up to grandparents)!
                std::vector<uint32_t> next_f;
                std::vector<uint8_t> seen_nf(out_nodes.size(), 0);
                for (uint32_t id : frontier) {
                    for (uint32_t p : all_parents[id])
                        if (!seen_nf[p] && !clone_is_new[p]) { seen_nf[p] = 1; next_f.push_back(p); }
                }
                if (next_f.empty()) break;
                frontier = std::move(next_f);
            } else {
                // Refresh frontier from remaining live fails
                frontier.clear();
            }
        }
        // Final reachability filter on g_fails
        auto reach = compute_reach();
        std::vector<SolverFail> live_fails;
        for (const auto &f : g_fails) {
            if (f.out_id < reach.size() && reach[f.out_id]) live_fails.push_back(f);
        }
        g_fails = std::move(live_fails);
        st_fails = g_fails.size();
    }

    // Bottom-up bound propagation (iterate until fixed point — DAG has small depth!)
    bool changed = true;
    int iters = 0;
    while (changed && iters < 250) {
        changed = false;
        iters++;
        for (uint32_t id = 0; id < out_nodes.size(); id++) {
            Node &n = out_nodes[id];
            if (n.tag == 2) continue;
            int add = (n.tag == 1) ? 2 : 1;
            int mx = n.bound;
            for (const auto &e : n.x) {
                int need = (int)out_nodes[e.child].bound + add;
                if (need > mx) mx = need;
            }
            if (mx > MAX_BOUND) {
                fprintf(stderr, "FATAL: bound exceeded 225 at node %u\n", id);
                st_fails++;
                break;
            }
            if (mx > n.bound) { n.bound = (uint8_t)mx; changed = true; }
        }
    }

    auto dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    printf("PATCH %s + %s (%d): %.2fs | orig_nodes=%zu out_nodes=%zu clones=%llu new=%llu\n",
           in_path, label(p0).c_str(), p0, dt, orig_nodes.size(), out_nodes.size(),
           (unsigned long long)st_clones, (unsigned long long)st_new_nodes);
    printf("  skipped_occ=%llu fast_skipped=%llu vcf12_rescued=%llu patched=%llu (v=%llu m=%llu) FAILS=%llu\n",
           (unsigned long long)st_skipped_occ, (unsigned long long)st_fast_skipped,
           (unsigned long long)st_vcf_patch,
           (unsigned long long)st_patched, (unsigned long long)st_vcf_patch, (unsigned long long)st_m_patch,
           (unsigned long long)st_fails);

    if (dump_path && !g_fails.empty()) {
        FILE *df = fopen(dump_path, "w");
        if (df) {
            for (const auto &f : g_fails) {
                fprintf(df, "FAIL orig=%u out=%u wcell=%s(%d)\n", f.orig_id, f.out_id,
                        f.wcell >= 0 ? label(f.wcell).c_str() : "NONE", f.wcell);
                fprintf(df, "B:");
                for (int c = 0; c < CELLS; c++) if (bb_has(f.b, CELL_BIT[c])) fprintf(df, " %s", label(c).c_str());
                fprintf(df, "\nW:");
                for (int c = 0; c < CELLS; c++) if (bb_has(f.w, CELL_BIT[c])) fprintf(df, " %s", label(c).c_str());
                fprintf(df, "\n");
            }
            fclose(df);
        }
    }

    if (g_trace_fails && !g_fails.empty() && g_fails.size() <= 10) {
        auto reach = compute_reach();
        std::vector<std::vector<uint32_t>> par(out_nodes.size());
        for (uint32_t u = 0; u < out_nodes.size(); u++) {
            if (!reach[u]) continue;
            for (const auto &e : out_nodes[u].x)
                if (e.child < par.size()) par[e.child].push_back(u);
        }
        std::vector<uint8_t> seen(out_nodes.size(), 0);
        for (const auto &f : g_fails) {
            uint32_t cur = f.out_id;
            if (cur >= out_nodes.size() || seen[cur]) continue;
            seen[cur] = 1;
            printf("=== TRACE fail out=%u orig=%u ===\n", cur, f.orig_id);
            for (int up = 0; up < 4 && cur < out_nodes.size(); up++) {
                printf("  ply-%d out=%u orig=%u tag=%d mv=%s", up, cur,
                       cur < clone_meta.size() ? clone_meta[cur].first : UINT32_MAX,
                       out_nodes[cur].tag,
                       out_nodes[cur].tag == 1 ? label(out_nodes[cur].move).c_str() : "V");
                if (cur < clone_b.size()) {
                    printf(" | B:");
                    for (int m = 0; m < 225; m++) if (bb_has(clone_b[cur], m)) printf(" %s", label(BIT_CELL[m]).c_str());
                    printf(" | W:");
                    for (int m = 0; m < 225; m++) if (bb_has(clone_w[cur], m)) printf(" %s", label(BIT_CELL[m]).c_str());
                }
                printf("\n");
                if (cur == new_root_id || par[cur].empty()) break;
                cur = par[cur][0];
            }
            fflush(stdout);
        }
    }

    if (st_fails > 0) {
        printf("INCOMPLETE %llu\n", (unsigned long long)st_fails);
        return 1;
    }

    // Garbage-collect unreachable nodes from new_root_id
    std::vector<uint8_t> reach(out_nodes.size(), 0);
    std::vector<uint32_t> stk = {new_root_id};
    reach[new_root_id] = 1;
    while (!stk.empty()) {
        uint32_t u = stk.back(); stk.pop_back();
        for (const auto &e : out_nodes[u].x) {
            if (!reach[e.child]) { reach[e.child] = 1; stk.push_back(e.child); }
        }
    }
    std::vector<uint32_t> remap(out_nodes.size(), UINT32_MAX);
    uint32_t final_nc = 0;
    for (uint32_t i = 0; i < out_nodes.size(); i++) if (reach[i]) remap[i] = final_nc++;

    // Serialize GKPC v1.1
    std::vector<uint8_t> buf;
    buf.reserve(6 * 1024 * 1024);
    wr_u8(buf, 'G'); wr_u8(buf, 'K'); wr_u8(buf, 'P'); wr_u8(buf, 'C');
    wr_u8(buf, 1); // version
    wr_u8(buf, SIZE);
    wr_u8(buf, 0); // freestyle
    wr_u8(buf, (uint8_t)g_vcf_cap);
    wr_u32(buf, final_nc);
    wr_u32(buf, remap[new_root_id]);
    wr_u8(buf, (uint8_t)orig_root_sym);
    wr_u8(buf, (uint8_t)orig_root_black.size());
    for (uint8_t c : orig_root_black) wr_u8(buf, c);
    wr_u8(buf, (uint8_t)(orig_root_white.size() + 1));
    for (uint8_t c : orig_root_white) wr_u8(buf, c);
    wr_u8(buf, (uint8_t)p0);

    for (uint32_t i = 0; i < out_nodes.size(); i++) {
        if (!reach[i]) continue;
        const Node &n = out_nodes[i];
        wr_u8(buf, n.tag);
        wr_u8(buf, n.bound);
        if (n.tag == 2) continue;
        if (n.tag == 1) wr_u8(buf, n.move);
        wr_line(buf, n.line);
        wr_templates(buf, n.defs);
        wr_u8(buf, (uint8_t)n.x.size());
        for (const auto &e : n.x) {
            wr_u8(buf, e.cell);
            uint64_t ref = ((uint64_t)remap[e.child] << 3) | (uint64_t)e.sym;
            wr_varint(buf, ref);
        }
    }

    FILE *of = fopen(out_path, "wb");
    if (!of) die("cannot write %s", out_path);
    if (fwrite(buf.data(), 1, buf.size(), of) != buf.size()) die("write error");
    fclose(of);
    printf("WROTE %s (%zu bytes, %u nodes, root_bound=%d)\n",
           out_path, buf.size(), final_nc, out_nodes[new_root_id].bound);
    return 0;
}
