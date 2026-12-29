/*
 * GKPC v1.1 coordinate-shift patcher for proving BlackWin 15 p0 (p0 = (7+dr, 7+dc))
 * from Peixu Yan's v2.2 H8 certificates (MIT/CC BY 4.0).
 *
 * Output is a 100% standard GKPC v1.1 certificate (nb=1, nw=1, vcf_cap=12) verified
 * by the UNMODIFIED original v2.2 C checker (gkpc_check) and Rust checker (checker-3)!
 *
 * Build: clang++ -O3 -mcpu=native -std=c++20 -Wall -Wextra -Wno-unused-function -o gkpc_shift_patch gkpc_shift_patch.cpp
 * Usage: gkpc_shift_patch IN.gkpc DR DC OUT.gkpc [--override-w CELL] [--fast-skip] [--dump-fails PATH] [--max-depth D] [--node-budget B]
 */
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdarg>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <unordered_map>
#include <vector>

static constexpr int SIZE = 15;
static constexpr int CELLS = 225;
static constexpr int MAX_VCF_CAP = 12;
static constexpr int MAX_BOUND = 225;

struct bb { uint64_t w[4]; };
static inline bb bb_zero() { return {{0,0,0,0}}; }
static inline bb bb_and(bb a, bb b) { for (int i=0;i<4;i++) a.w[i]&=b.w[i]; return a; }
static inline bb bb_or(bb a, bb b) { for (int i=0;i<4;i++) a.w[i]|=b.w[i]; return a; }
static inline bb bb_xor(bb a, bb b) { for (int i=0;i<4;i++) a.w[i]^=b.w[i]; return a; }
static inline bb bb_andnot(bb a, bb b) { for (int i=0;i<4;i++) a.w[i]&=~b.w[i]; return a; }
static inline bool bb_any(bb a) { return (a.w[0]|a.w[1]|a.w[2]|a.w[3])!=0; }
static inline bool bb_eq(bb a, bb b) { return !bb_any(bb_xor(a,b)); }
static inline int bb_pop(bb a) {
    return __builtin_popcountll(a.w[0])+__builtin_popcountll(a.w[1])+
           __builtin_popcountll(a.w[2])+__builtin_popcountll(a.w[3]);
}
static inline bool bb_has(bb a, int bit) { return ((a.w[bit>>6]>>(bit&63))&1)!=0; }
static inline void bb_set(bb *a, int bit) { a->w[bit>>6]|=1ULL<<(bit&63); }
static inline int bb_first(bb a) {
    for (int i=0;i<4;i++) if (a.w[i]) return i*64+__builtin_ctzll(a.w[i]);
    return -1;
}
static inline bb bb_shr(bb a, int k) {
    bb r=bb_zero(); int q=k>>6, s=k&63;
    for (int i=0;i<4;i++) {
        uint64_t v=0;
        if (i+q<4) v=a.w[i+q]>>s;
        if (s && i+q+1<4) v|=a.w[i+q+1]<<(64-s);
        r.w[i]=v;
    }
    return r;
}
static inline bb bb_shl(bb a, int k) {
    bb r=bb_zero(); int q=k>>6, s=k&63;
    for (int i=0;i<4;i++) {
        uint64_t v=0;
        if (i-q>=0) v=a.w[i-q]<<s;
        if (s && i-q-1>=0) v|=a.w[i-q-1]>>(64-s);
        r.w[i]=v;
    }
    return r;
}

static const int DIR[4] = {1, 16, 17, 15};
static bb ONBOARD, VALID[4];
static int CELL_BIT[CELLS], BIT_CELL[256], SYMT[8][CELLS];
static const int SYM_INV[8] = {0,3,2,1,4,5,6,7};

static void init_tables() {
    for (int i=0;i<256;i++) BIT_CELL[i]=-1;
    ONBOARD=bb_zero();
    for (int c=0;c<CELLS;c++) {
        int b=(c/SIZE)*16+c%SIZE; CELL_BIT[c]=b; BIT_CELL[b]=c; bb_set(&ONBOARD,b);
    }
    for (int d=0;d<4;d++) {
        VALID[d]=bb_zero();
        for (int c=0;c<CELLS;c++) {
            int r=c/SIZE, col=c%SIZE, ok=1;
            for (int i=0;i<5&&ok;i++) {
                int rr=r, cc=col;
                if (DIR[d]==1) cc+=i; else if (DIR[d]==16) rr+=i;
                else if (DIR[d]==17) {rr+=i;cc+=i;} else {rr+=i;cc-=i;}
                ok = rr>=0 && rr<SIZE && cc>=0 && cc<SIZE;
            }
            if (ok) bb_set(&VALID[d], CELL_BIT[c]);
        }
    }
    for (int c=0;c<CELLS;c++) {
        int r=c/SIZE, col=c%SIZE, m=SIZE-1;
        int img[8][2]={{r,col},{col,m-r},{m-r,m-col},{m-col,r},{r,m-col},{m-r,col},{col,r},{m-col,m-r}};
        for (int s=0;s<8;s++) SYMT[s][c]=img[s][0]*SIZE+img[s][1];
    }
}

static inline int shift_cell(int c, int dr, int dc) {
    int r = c / SIZE + dr, col = c % SIZE + dc;
    if (r < 0 || r >= SIZE || col < 0 || col >= SIZE) return -1;
    return r * SIZE + col;
}
static inline void shift_delta_sym(int s, int dr, int dc, int &odr, int &odc) {
    switch (s) {
        case 0: odr=dr; odc=dc; break;
        case 1: odr=dc; odc=-dr; break;
        case 2: odr=-dr; odc=-dc; break;
        case 3: odr=-dc; odc=dr; break;
        case 4: odr=dr; odc=-dc; break;
        case 5: odr=-dr; odc=dc; break;
        case 6: odr=dc; odc=dr; break;
        case 7: odr=-dc; odc=-dr; break;
    }
}
static int SYM_COMP[8][8];
static void init_sym_comp() {
    for (int a=0;a<8;a++) for (int b=0;b<8;b++) for (int c=0;c<8;c++) {
        int ok=1; for (int p=0;p<CELLS;p++) if (SYMT[a][SYMT[b][p]]!=SYMT[c][p]) { ok=0; break; }
        if (ok) { SYM_COMP[a][b]=c; break; }
    }
}

static inline void scan_all(bb own, bb opp, bb *fives, bb *fours, bb *threes) {
    bb f=bb_zero(), t4=bb_zero(), t3=bb_zero();
    for (int d=0;d<4;d++) {
        int s=DIR[d];
        bb a=own, b=bb_shr(own,s), c=bb_shr(own,2*s), e=bb_shr(own,3*s), g=bb_shr(own,4*s);
        bb o=bb_or(bb_or(bb_or(opp,bb_shr(opp,s)),bb_or(bb_shr(opp,2*s),bb_shr(opp,3*s))),bb_shr(opp,4*s));
        bb s1=bb_xor(bb_xor(a,b),c);
        bb c1=bb_or(bb_or(bb_and(a,b),bb_and(a,c)),bb_and(b,c));
        bb s2=bb_xor(e,g), c2=bb_and(e,g);
        bb ones=bb_xor(s1,s2), c3=bb_and(s1,s2);
        bb twos=bb_xor(bb_xor(c1,c2),c3);
        bb quad=bb_or(bb_or(bb_and(c1,c2),bb_and(c1,c3)),bb_and(c2,c3));
        bb live=bb_andnot(VALID[d],o);
        if (fives) { bb eq4=bb_and(live,bb_andnot(bb_andnot(quad,ones),twos)); for (int i=0;i<5;i++) f=bb_or(f,bb_shl(eq4,i*s)); }
        if (fours) { bb eq3=bb_and(live,bb_andnot(bb_and(ones,twos),quad)); for (int i=0;i<5;i++) t4=bb_or(t4,bb_shl(eq3,i*s)); }
        if (threes) { bb eq2=bb_and(live,bb_andnot(bb_andnot(twos,ones),quad)); for (int i=0;i<5;i++) t3=bb_or(t3,bb_shl(eq2,i*s)); }
    }
    bb empty=bb_andnot(bb_andnot(ONBOARD,own),opp);
    if (fives) *fives=bb_and(f,empty);
    if (fours) *fours=bb_and(t4,empty);
    if (threes) *threes=bb_and(t3,empty);
}
static inline void scan(bb own, bb opp, bb *fives, bb *fours) { scan_all(own,opp,fives,fours,nullptr); }
static inline bb five_points(bb own, bb opp) { bb f; scan(own,opp,&f,nullptr); return f; }
static inline bb map_bb(int s, bb x) {
    bb r=bb_zero();
    while (bb_any(x)) { int bit=bb_first(x); x.w[bit>>6]&=x.w[bit>>6]-1; bb_set(&r,CELL_BIT[SYMT[s][BIT_CELL[bit]]]); }
    return r;
}
static std::string label(int cell) {
    char buf[8]; snprintf(buf,sizeof buf,"%c%d","ABCDEFGHIJKLMNO"[cell%SIZE],SIZE-cell/SIZE); return buf;
}

// ------------------------------------------------------------- VCF memo
struct memo_t { bb b,w; int8_t lo_true,hi_false; uint8_t used; };
static constexpr int MEMO_BITS = 22;
static std::vector<memo_t> memo(1u<<MEMO_BITS);
static inline uint64_t pos_hash(bb b, bb w) {
    uint64_t h=0x9E3779B97F4A7C15ULL;
    for (int i=0;i<4;i++) {
        h^=b.w[i]+0x632BE59BD9B4E019ULL+(h<<6)+(h>>2);
        h^=w.w[i]*0xC2B2AE3D27D4EB4FULL+(h<<6)+(h>>2);
    }
    h^=h>>31; h*=0x94D049BB133111EBULL; return h^(h>>29);
}
static int vcf(bb b, bb w, int k) {
    if (k<=0) return 0;
    bb fb,quads; scan(b,w,&fb,&quads);
    if (bb_any(fb)) return 1;
    if (k==1) return 0;
    memo_t *slot=&memo[pos_hash(b,w)&((1u<<MEMO_BITS)-1)];
    int hit=slot->used && bb_eq(slot->b,b) && bb_eq(slot->w,w);
    if (hit) {
        if (slot->lo_true>0 && slot->lo_true<=k) return 1;
        if (slot->hi_false>=k) return 0;
    }
    int res=0;
    bb fw=five_points(w,b);
    if (bb_pop(fw)<2) {
        bb cand=bb_any(fw)?fw:quads;
        while (bb_any(cand)&&!res) {
            int m=bb_first(cand); cand.w[m>>6]&=cand.w[m>>6]-1;
            bb b2=b; bb_set(&b2,m);
            if (bb_any(five_points(w,b2))) continue;
            bb f=five_points(b2,w); int n=bb_pop(f);
            if (!n) continue;
            if (n>=2) { res=1; break; }
            res=vcf(b2,bb_or(w,f),k-1);
        }
    }
    hit=slot->used && bb_eq(slot->b,b) && bb_eq(slot->w,w);
    if (!hit) { slot->used=1; slot->b=b; slot->w=w; slot->lo_true=0; slot->hi_false=0; }
    if (res) { if (slot->lo_true==0||k<slot->lo_true) slot->lo_true=(int8_t)k; }
    else if (k>slot->hi_false) slot->hi_false=(int8_t)k;
    return res;
}
static int vcf_min_k(bb b, bb w, int kmax) {
    if (!vcf(b,w,kmax)) return 0;
    for (int k=1;k<=kmax;k++) if (vcf(b,w,k)) return k;
    return kmax;
}
static inline int vcf_after(bb b, bb w, int bit, int k) { if (k<2) return 0; bb_set(&w,bit); return vcf(b,w,k); }

// ------------------------------------------------------------- GKPC structs
struct Entry { uint8_t cell; uint32_t child; uint8_t sym; };
struct Tmpl { uint8_t move; std::vector<uint8_t> line; std::vector<Tmpl> subs; };
struct Node {
    uint8_t tag=1, bound=1, move=0;
    std::vector<uint8_t> line;
    std::vector<Tmpl> defs;
    std::vector<Entry> x;
};
static void die(const char *fmt, ...) {
    va_list ap; va_start(ap,fmt); vfprintf(stderr,fmt,ap); fputc('\n',stderr); va_end(ap); exit(2);
}

static const uint8_t *gdata; static size_t gdata_len, grpos;
static uint8_t rd_u8() { if (grpos>=gdata_len) die("E_TRUNCATED"); return gdata[grpos++]; }
static uint32_t rd_u32() { uint32_t v=0; for (int i=0;i<4;i++) v|=(uint32_t)rd_u8()<<(8*i); return v; }
static uint64_t rd_varint() {
    uint64_t val=0; int sh=0;
    for (;;) { uint8_t b=rd_u8(); val|=(uint64_t)(b&0x7F)<<sh; if (!(b&0x80)) return val; sh+=7; }
}
static std::vector<uint8_t> rd_line() { uint8_t n=rd_u8(); std::vector<uint8_t> v(n); for (int i=0;i<n;i++) v[i]=rd_u8(); return v; }
static std::vector<Tmpl> rd_tmpls() {
    uint8_t n=rd_u8(); std::vector<Tmpl> r(n);
    for (int i=0;i<n;i++) { r[i].move=rd_u8(); r[i].line=rd_line(); r[i].subs=rd_tmpls(); }
    return r;
}
static int orig_vcf_cap, orig_root_sym; static uint32_t orig_root_id;
static std::vector<uint8_t> orig_root_black, orig_root_white;
static std::vector<Node> orig_nodes;
static void parse_gkpc(const char *path) {
    FILE *fp=fopen(path,"rb"); if (!fp) die("cannot open %s",path);
    fseek(fp,0,SEEK_END); long sz=ftell(fp); fseek(fp,0,SEEK_SET);
    std::vector<uint8_t> buf(sz); if (fread(buf.data(),1,sz,fp)!=(size_t)sz) die("read err"); fclose(fp);
    gdata=buf.data(); gdata_len=sz; grpos=0;
    uint8_t magic[4]; for (int i=0;i<4;i++) magic[i]=rd_u8();
    if (memcmp(magic,"GKPC",4)!=0) die("E_MAGIC");
    if (rd_u8()!=1||rd_u8()!=SIZE||rd_u8()!=0) die("bad hdr");
    orig_vcf_cap=rd_u8(); uint32_t nc=rd_u32(); orig_root_id=rd_u32(); orig_root_sym=rd_u8();
    uint8_t nb=rd_u8(); orig_root_black.resize(nb); for (int i=0;i<nb;i++) orig_root_black[i]=rd_u8();
    uint8_t nw=rd_u8(); orig_root_white.resize(nw); for (int i=0;i<nw;i++) orig_root_white[i]=rd_u8();
    orig_nodes.resize(nc);
    for (uint32_t id=0;id<nc;id++) {
        Node &n=orig_nodes[id]; n.tag=rd_u8(); n.bound=rd_u8();
        if (n.tag==2) continue;
        if (n.tag==1) n.move=rd_u8();
        n.line=rd_line(); n.defs=rd_tmpls();
        int cnt=rd_u8(); n.x.resize(cnt);
        for (int i=0;i<cnt;i++) { n.x[i].cell=rd_u8(); uint64_t ref=rd_varint(); n.x[i].child=(uint32_t)(ref>>3); n.x[i].sym=(uint8_t)(ref&7); }
    }
}
static void wr_u8(std::vector<uint8_t>&o,uint8_t v){o.push_back(v);}
static void wr_u32(std::vector<uint8_t>&o,uint32_t v){for(int i=0;i<4;i++)o.push_back((uint8_t)(v>>(8*i)));}
static void wr_varint(std::vector<uint8_t>&o,uint64_t v){do{uint8_t b=(uint8_t)(v&0x7F);v>>=7;if(v)b|=0x80;o.push_back(b);}while(v);}
static void wr_line(std::vector<uint8_t>&o,const std::vector<uint8_t>&l){wr_u8(o,(uint8_t)l.size());for(uint8_t c:l)wr_u8(o,c);}
static void wr_tmpls(std::vector<uint8_t>&o,const std::vector<Tmpl>&ts){wr_u8(o,(uint8_t)ts.size());for(const auto&t:ts){wr_u8(o,t.move);wr_line(o,t.line);wr_tmpls(o,t.subs);}}

static bool shift_tmpl(const Tmpl &in, int dr, int dc, Tmpl &out) {
    int m=shift_cell(in.move,dr,dc); if (m<0) return false;
    out.move=(uint8_t)m;
    out.line.clear(); out.line.reserve(in.line.size());
    for (uint8_t c:in.line) { int sc=shift_cell(c,dr,dc); if (sc<0) return false; out.line.push_back((uint8_t)sc); }
    out.subs.clear();
    for (const auto &s:in.subs) { Tmpl so; if (shift_tmpl(s,dr,dc,so)) out.subs.push_back(std::move(so)); }
    return true;
}

static int g_vcf_cap = MAX_VCF_CAP;
static int line_eval(bb b, bb w, const uint8_t *line, int k, bb *rel) {
    *rel=bb_zero();
    for (int i=0;i<k;i++) {
        int m=CELL_BIT[line[i]];
        if (bb_has(b,m)||bb_has(w,m)) return 0;
        bb fw,tw; scan(w,b,&fw,&tw);
        bb mm=bb_zero(); bb_set(&mm,m);
        if (bb_any(bb_andnot(fw,mm))) return 0;
        if (bb_has(five_points(b,w),m)) return 0;
        *rel=bb_or(bb_or(*rel,tw),mm);
        bb_set(&b,m);
        bb f=five_points(b,w);
        if (!bb_any(f)||bb_any(five_points(w,b))) return 0;
        if (i<k-1) { if (bb_pop(f)!=1) return 0; *rel=bb_or(*rel,f); w=bb_or(w,f); }
        else { if (bb_pop(f)<2) return 0; *rel=bb_or(*rel,f); }
    }
    return k;
}
static int default_ok(bb b, bb w, int wbit, const Tmpl &t, int budget) {
    int d=CELL_BIT[t.move];
    if (budget<2||d==wbit||bb_has(b,d)||bb_has(w,d)) return 0;
    bb_set(&w,wbit);
    if (bb_has(five_points(b,w),d)) return 1;
    bb_set(&b,d);
    if (bb_any(five_points(w,b))) return 0;
    int inner=budget-2; bb rel=bb_zero();
    if (!t.line.empty()) { int k=line_eval(b,w,t.line.data(),(int)t.line.size(),&rel); if (!k||2*k+2>inner) return 0; }
    bb empty=bb_andnot(ONBOARD,bb_or(b,w)); if (!bb_any(empty)) return 0;
    bb fb=five_points(b,w); int nfb=bb_pop(fb);
    int kmax=std::min(inner/2,g_vcf_cap);
    while (bb_any(empty)) {
        int v=bb_first(empty); empty.w[v>>6]&=empty.w[v>>6]-1;
        if (inner>=2&&(nfb>=2||(nfb==1&&!bb_has(fb,v)))) continue;
        if (!t.line.empty()&&!bb_has(rel,v)) continue;
        if (vcf_after(b,w,v,kmax)) continue;
        int ok=0; for (size_t i=0;i<t.subs.size()&&!ok;i++) ok=default_ok(b,w,v,t.subs[i],inner);
        if (!ok) return 0;
    }
    return 1;
}

// ------------------------------------------------------------- Output DAG & solver
static std::vector<Node> out_nodes;
static std::unordered_map<uint64_t, uint32_t> clone_map;
static std::vector<bb> clone_b, clone_w;
static std::vector<uint8_t> clone_done, clone_is_new;
struct CloneMeta { uint32_t orig_id; int8_t dr, dc; };
static std::vector<CloneMeta> clone_meta;
struct SolverFail { uint32_t out_id, orig_id; int wcell; bb b, w; };
static std::vector<SolverFail> g_fails;
static int g_max_depth=5, g_forced_left=4, g_max_branch=8, g_node_budget=40000, g_max_rounds=8, g_quiet_ms=20000, g_patch_ms=400, g_dfpn_nodes=30000, g_dfpn_ms=4000;
static std::chrono::steady_clock::time_point g_quiet_deadline, g_patch_deadline;
static uint64_t st_clones=0, st_new=0, st_patched=0, st_vcf=0, st_fails=0;

static uint32_t add_new_node(Node n) {
    uint32_t id=(uint32_t)out_nodes.size();
    out_nodes.push_back(std::move(n));
    clone_b.push_back(bb_zero()); clone_w.push_back(bb_zero());
    clone_done.push_back(1); clone_is_new.push_back(1);
    clone_meta.push_back({UINT32_MAX,0,0}); st_new++; return id;
}

static uint32_t get_or_create_clone(uint32_t orig_id, int dr, int dc, bb lb, bb lw, bool override_flag) {
    uint64_t key = ((uint64_t)orig_id << 16) | ((uint64_t)(uint8_t)(dr+32) << 8) | (uint64_t)(uint8_t)(dc+32);
    if (!override_flag) {
        auto it=clone_map.find(key);
        if (it!=clone_map.end()) {
            uint32_t cid=it->second;
            if (!bb_eq(clone_b[cid],lb)||!bb_eq(clone_w[cid],lw)) {
                // Can happen when override_w shifts differently; create fresh clone!
                uint32_t nid=(uint32_t)out_nodes.size();
                out_nodes.push_back(orig_nodes[orig_id]);
                clone_b.push_back(lb); clone_w.push_back(lw);
                clone_done.push_back(0); clone_is_new.push_back(0);
                clone_meta.push_back({orig_id,(int8_t)dr,(int8_t)dc}); st_clones++; return nid;
            }
            return cid;
        }
    }
    uint32_t cid=(uint32_t)out_nodes.size();
    out_nodes.push_back(orig_nodes[orig_id]);
    clone_b.push_back(lb); clone_w.push_back(lw);
    clone_done.push_back(0); clone_is_new.push_back(0);
    clone_meta.push_back({orig_id,(int8_t)dr,(int8_t)dc});
    if (!override_flag) clone_map[key]=cid;
    st_clones++; return cid;
}

static bool find_pass_line_dfs(bb b, bb w, int depth, int max_len, std::vector<uint8_t>&cur, bb &rel_out, std::vector<uint8_t>&best, bb &best_rel) {
    bb fw,tw; scan(w,b,&fw,&tw); int nfw=bb_pop(fw); if (nfw>=2) return false;
    bb fb,quads; scan(b,w,&fb,&quads);
    bb cands=bb_andnot(nfw==1?fw:quads,fb);
    while (bb_any(cands)) {
        int m=bb_first(cands); cands.w[m>>6]&=cands.w[m>>6]-1;
        bb b2=b; bb_set(&b2,m);
        if (bb_any(five_points(w,b2))) continue;
        bb f=five_points(b2,w); int nf=bb_pop(f); if (!nf) continue;
        bb mm=bb_zero(); bb_set(&mm,m);
        bb nr=bb_or(bb_or(rel_out,tw),mm);
        cur.push_back((uint8_t)BIT_CELL[m]);
        if (nf>=2) { best=cur; best_rel=bb_or(nr,f); cur.pop_back(); return true; }
        if (depth+1<max_len) { bb nr2=bb_or(nr,f); if (find_pass_line_dfs(b2,bb_or(w,f),depth+1,max_len,cur,nr2,best,best_rel)) { cur.pop_back(); return true; } }
        cur.pop_back();
    }
    return false;
}
static bool find_pass_line(bb b, bb w, int max_len, std::vector<uint8_t>&line_out, bb &rel_out) {
    for (int len=1;len<=max_len;len++) { std::vector<uint8_t> cur; bb rel=bb_zero(); if (find_pass_line_dfs(b,w,0,len,cur,rel,line_out,rel_out)) return true; }
    return false;
}
struct PosKey { bb b,w; bool operator==(const PosKey&o)const{return bb_eq(b,o.b)&&bb_eq(w,o.w);} };
struct PosHash { size_t operator()(const PosKey&k)const{return (size_t)pos_hash(k.b,k.w);} };
static std::unordered_map<PosKey,uint32_t,PosHash> win_memo;
static std::unordered_map<PosKey,int,PosHash> fail_memo;

static bool eval_b_move(bb b, bb w, int m, int line_max, std::vector<uint8_t>&line_out, std::vector<int>&rem) {
    bb b2=b; bb_set(&b2,m);
    if (bb_any(five_points(w,b2))) return false;
    bb fb=five_points(b2,w); int nfb=bb_pop(fb);
    if (nfb==1) {
        line_out.clear(); rem.clear();
        int fbit=bb_first(fb);
        if (!vcf_after(b2,w,fbit,g_vcf_cap)) rem.push_back(BIT_CELL[fbit]);
        return true;
    }
    bb rel=bb_zero(); if (!find_pass_line(b2,w,line_max,line_out,rel)) return false;
    bb r=bb_andnot(rel,bb_or(b2,w)); rem.clear();
    while (bb_any(r)) {
        int v=bb_first(r); r.w[v>>6]&=r.w[v>>6]-1;
        if (nfb>=2||(nfb==1&&!bb_has(fb,v))) continue;
        if (vcf_after(b2,w,v,g_vcf_cap)) continue;
        rem.push_back(BIT_CELL[v]);
    }
    return true;
}
static uint32_t emit_m_tight(bb b, bb w, int mc, const std::vector<uint8_t>&line, const std::vector<std::pair<int,uint32_t>>&ch) {
    bb b2=b; bb_set(&b2,CELL_BIT[mc]); bb fb=five_points(b2,w); int nfb=bb_pop(fb);
    bb rel=bb_zero();
    if (!line.empty() && !line_eval(b2,w,line.data(),(int)line.size(),&rel)) return UINT32_MAX;
    int wb=2; if (!line.empty()) wb=std::max(wb,2*(int)line.size()+2);
    for (auto &[wc,cid]:ch) wb=std::max(wb,(int)out_nodes[cid].bound+1);
    bb empty=bb_andnot(ONBOARD,bb_or(b2,w));
    while (bb_any(empty)) {
        int v=bb_first(empty); empty.w[v>>6]&=empty.w[v>>6]-1;
        int c=BIT_CELL[v]; bool is_x=false;
        for (auto &[wc,cid]:ch) if (wc==c){is_x=true;break;}
        if (is_x) continue;
        if (nfb>=2||(nfb==1&&!bb_has(fb,v))) continue;
        if (!line.empty()&&!bb_has(rel,v)) continue;
        bb w2=w; bb_set(&w2,v); int k=vcf_min_k(b2,w2,g_vcf_cap); if (!k) return UINT32_MAX;
        wb=std::max(wb,2*k);
    }
    if (wb+1>MAX_BOUND) return UINT32_MAX;
    Node n; n.tag=1; n.bound=(uint8_t)(wb+1); n.move=(uint8_t)mc; n.line=line;
    for (auto &[wc,cid]:ch) n.x.push_back({(uint8_t)wc,cid,0});
    std::sort(n.x.begin(),n.x.end(),[](const Entry&a,const Entry&b){return a.cell<b.cell;});
    return add_new_node(std::move(n));
}

static uint32_t solve_b(bb b, bb w, int depth, int fl, int mb, int &nl) {
    if (nl--<=0) return UINT32_MAX;
    if (g_patch_ms>0 && (nl&63)==0 && std::chrono::steady_clock::now()>=g_patch_deadline) { nl=0; return UINT32_MAX; }
    PosKey key{b,w};
    if (auto it=win_memo.find(key); it!=win_memo.end()) return it->second;
    int sk=depth*8+fl;
    if (auto fit=fail_memo.find(key); fit!=fail_memo.end() && fit->second>=sk) return UINT32_MAX;
    bb fb,q,t; scan_all(b,w,&fb,&q,&t);
    if (bb_any(fb)) { Node n; n.tag=1; n.bound=1; n.move=(uint8_t)BIT_CELL[bb_first(fb)]; uint32_t id=add_new_node(std::move(n)); win_memo[key]=id; return id; }
    bb fw,wq,wt; scan_all(w,b,&fw,&wq,&wt);
    int nfw=bb_pop(fw); if (nfw>=2) { fail_memo[key]=sk; return UINT32_MAX; }
    if (int vk=vcf_min_k(b,w,g_vcf_cap); vk>0) { Node n; n.tag=2; n.bound=(uint8_t)(2*vk-1); uint32_t id=add_new_node(std::move(n)); win_memo[key]=id; return id; }
    if (nfw==1) {
        if (fl<=0) { fail_memo[key]=sk; return UINT32_MAX; }
        int m=bb_first(fw); std::vector<uint8_t> line; std::vector<int> rem;
        if (eval_b_move(b,w,m,4,line,rem) && (int)rem.size()<=mb) {
            std::vector<std::pair<int,uint32_t>> ch; bool ok=true; bb b2=b; bb_set(&b2,m);
            for (int wc:rem) { bb w2=w; bb_set(&w2,CELL_BIT[wc]); uint32_t cid=solve_b(b2,w2,depth,fl-1,mb,nl); if (cid==UINT32_MAX){ok=false;break;} ch.push_back({wc,cid}); }
            if (ok) { uint32_t id=emit_m_tight(b,w,BIT_CELL[m],line,ch); if (id!=UINT32_MAX){win_memo[key]=id;return id;} }
        }
        fail_memo[key]=sk; return UINT32_MAX;
    }
    if (depth<=0) { fail_memo[key]=sk; return UINT32_MAX; }
    struct Cand { int m,sc; std::vector<uint8_t> line; std::vector<int> rem; };
    std::vector<Cand> cands;
    bb pool=bb_or(bb_or(q,t),bb_or(wq,wt));
    while (bb_any(pool)) {
        int m=bb_first(pool); pool.w[m>>6]&=pool.w[m>>6]-1;
        Cand c; c.m=m;
        if (!eval_b_move(b,w,m,3,c.line,c.rem)) continue;
        if (c.rem.empty()) { uint32_t id=emit_m_tight(b,w,BIT_CELL[m],c.line,{}); if (id!=UINT32_MAX){win_memo[key]=id;return id;} }
        if ((int)c.rem.size()>mb) continue;
        c.sc=(int)c.rem.size()*100+(bb_has(q,m)?20:0)+(int)c.line.size()*5;
        cands.push_back(std::move(c));
    }
    std::sort(cands.begin(),cands.end(),[](const Cand&a,const Cand&b){return a.sc<b.sc;});
    int lim=std::min((int)cands.size(),depth>=3?16:10);
    for (int i=0;i<lim && nl>0;i++) {
        const auto &c=cands[i]; bb b2=b; bb_set(&b2,c.m);
        std::vector<std::pair<int,uint32_t>> ch; bool ok=true;
        for (int wc:c.rem) { bb w2=w; bb_set(&w2,CELL_BIT[wc]); uint32_t cid=solve_b(b2,w2,depth-1,fl,mb,nl); if (cid==UINT32_MAX){ok=false;break;} ch.push_back({wc,cid}); }
        if (ok) { uint32_t id=emit_m_tight(b,w,BIT_CELL[c.m],c.line,ch); if (id!=UINT32_MAX){win_memo[key]=id;return id;} }
    }
    if (nl>0) fail_memo[key]=sk;
    return UINT32_MAX;
}

static uint32_t solve_black_pos(bb b, bb w) {
    PosKey key{b,w};
    if (auto it=win_memo.find(key); it!=win_memo.end()) return it->second;
    if (int vk=vcf_min_k(b,w,g_vcf_cap); vk>0) { Node n; n.tag=2; n.bound=(uint8_t)(2*vk-1); uint32_t id=add_new_node(std::move(n)); win_memo[key]=id; return id; }
    if (fail_memo.size()>300000) fail_memo.clear();
    if (g_patch_ms>0) g_patch_deadline=std::chrono::steady_clock::now()+std::chrono::milliseconds(g_patch_ms);
    for (int d=1;d<=g_max_depth;d++) {
        if (g_patch_ms>0 && std::chrono::steady_clock::now()>=g_patch_deadline) break;
        int nl=(d<=2)?4000:(d<=3?15000:(d<=4?35000:g_node_budget));
        int mb=(d<=2)?10:(d<=3?8:g_max_branch);
        int fl=(d<=2)?2:g_forced_left;
        uint32_t id=solve_b(b,w,d,fl,mb,nl);
        if (id!=UINT32_MAX) return id;
    }
    return UINT32_MAX;
}

static bool g_in_repair = false;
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
        if (eval_b_move(b, w, m, 6, c.line, c.rem) && c.rem.size() <= 14) {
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
            DfpnCand c; c.m = m;             if (!eval_b_move(b, w, m, 6, c.line, c.rem)) continue;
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
    if (auto wt = win_memo.find(k); wt != win_memo.end()) return wt->second;
    bb fb = five_points(b, w);
    if (bb_any(fb)) {
        Node n; n.tag = 1; n.bound = 1; n.move = (uint8_t)BIT_CELL[bb_first(fb)];
        uint32_t id = add_new_node(std::move(n));
        emitted[k] = id; win_memo[k] = id; return id;
    }
    if (int vk = vcf_min_k(b, w, g_vcf_cap); vk > 0) {
        Node n; n.tag = 2; n.bound = (uint8_t)(2 * vk - 1);
        uint32_t id = add_new_node(std::move(n));
        emitted[k] = id; win_memo[k] = id; return id;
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
    emitted[k] = id; win_memo[k] = id;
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


static uint32_t emit_quiet_block_node(bb b, bb w, int mc, int qleft) {
    int m=CELL_BIT[mc]; if (bb_has(b,m)||bb_has(w,m)) return UINT32_MAX;
    bb b2=b; bb_set(&b2,m); if (bb_any(five_points(w,b2))) return UINT32_MAX;
    bb fb=five_points(b2,w); int nfb=bb_pop(fb);
    bb empty=bb_andnot(ONBOARD,bb_or(b2,w)); if (!bb_any(empty)) return UINT32_MAX;
    std::vector<int> fq,rq;
    while (bb_any(empty)) {
        int v=bb_first(empty); empty.w[v>>6]&=empty.w[v>>6]-1;
        if (nfb>=2||(nfb==1&&!bb_has(fb,v))) continue;
        bb w2=w; bb_set(&w2,v); bb f2,t2; scan(w2,b2,&f2,&t2);
        if (bb_any(f2)||bb_any(t2)) fq.push_back(v); else rq.push_back(v);
    }
    std::vector<Entry> xs; int max_b=3; // IMM requires w_budget = bound - 1 >= 2!
    auto run_l=[&](const std::vector<int>&ls)->bool {
        for (int v:ls) {
            if (g_quiet_ms>0 && std::chrono::steady_clock::now()>=g_quiet_deadline) return false;
            bb w2=w; bb_set(&w2,v); uint32_t cid=UINT32_MAX;
            bb fw=five_points(w2,b2); int nfw=bb_pop(fw);
            if (nfw>=2) return false;
            if (nfw==1) { if (qleft<=0) return false; cid=emit_quiet_block_node(b2,w2,BIT_CELL[bb_first(fw)],qleft-1); }
            else {
                PosKey key{b2,w2};
                if (auto it=win_memo.find(key); it!=win_memo.end()) cid=it->second;
                else if (int vk=vcf_min_k(b2,w2,g_vcf_cap); vk>0) { Node vn; vn.tag=2; vn.bound=(uint8_t)(2*vk-1); cid=add_new_node(std::move(vn)); win_memo[key]=cid; }
                else {
                    if (g_patch_ms>0) {
                        auto d1=std::chrono::steady_clock::now()+std::chrono::milliseconds(g_patch_ms);
                        g_patch_deadline=(g_quiet_ms>0 && g_quiet_deadline<d1)?g_quiet_deadline:d1;
                    }
                    for (int d=1;d<=5 && cid==UINT32_MAX;d++) {
                        if (g_patch_ms>0 && std::chrono::steady_clock::now()>=g_patch_deadline) break;
                        if (g_quiet_ms>0 && std::chrono::steady_clock::now()>=g_quiet_deadline) return false;
                        int nl=(d<=2)?4000:(d<=3?12000:35000);
                        cid=solve_b(b2,w2,d,4,(d<=2)?10:8,nl);
                    }
                    if (cid==UINT32_MAX && g_in_repair && !(g_quiet_ms>0 && std::chrono::steady_clock::now()>=g_quiet_deadline)) {
                        int ms=std::min(g_dfpn_ms, 2000);
                        if (g_quiet_ms>0) { int rm=(int)std::chrono::duration_cast<std::chrono::milliseconds>(g_quiet_deadline-std::chrono::steady_clock::now()).count(); if (rm>0) ms=std::min(ms,rm); }
                        cid=dfpn_solve_to_gkpc(b2,w2,std::min(g_dfpn_nodes, 20000),ms);
                    }
                }
            }
            if (cid==UINT32_MAX) return false;
            max_b=std::max(max_b,(int)out_nodes[cid].bound+2);
            xs.push_back({(uint8_t)BIT_CELL[v],cid,0});
        }
        return true;
    };
    if (!run_l(fq)||!run_l(rq)||max_b>MAX_BOUND) return UINT32_MAX;
    std::sort(xs.begin(),xs.end(),[](const Entry&a,const Entry&b){return a.cell<b.cell;});
    Node n; n.tag=1; n.bound=(uint8_t)max_b; n.move=(uint8_t)mc; n.x=std::move(xs);
    return add_new_node(std::move(n));
}
static uint32_t try_quiet_block(bb b, bb w) {
    bb fw,tw; scan(w,b,&fw,&tw); int nfw=bb_pop(fw);
    if (nfw>=2) return UINT32_MAX;
    bb cands = bb_zero();
    if (nfw==1) cands = fw;
    else {
        cands = tw;
        for (int d=0;d<4;d++) {
            int s=DIR[d];
            bb a=w, b_=bb_shr(w,s), c=bb_shr(w,2*s), e=bb_shr(w,3*s), g=bb_shr(w,4*s);
            bb o=bb_or(bb_or(bb_or(b,bb_shr(b,s)),bb_or(bb_shr(b,2*s),bb_shr(b,3*s))),bb_shr(b,4*s));
            bb s1=bb_xor(bb_xor(a,b_),c);
            bb c1=bb_or(bb_or(bb_and(a,b_),bb_and(a,c)),bb_and(b_,c));
            bb s2=bb_xor(e,g), c2=bb_and(e,g);
            bb c3=bb_and(s1,s2);
            bb twos=bb_xor(bb_xor(c1,c2),c3);
            bb quad=bb_or(bb_or(bb_and(c1,c2),bb_and(c1,c3)),bb_and(c2,c3));
            bb live=bb_andnot(VALID[d],o);
            bb ge2=bb_and(live,bb_or(twos,quad));
            for (int i=0;i<5;i++) cands=bb_or(cands,bb_shl(ge2,i*s));
        }
        cands=bb_andnot(cands,bb_or(b,w));
    }
    struct QC{int m,sc;}; std::vector<QC> qcs;
    while (bb_any(cands)) {
        int m=bb_first(cands); cands.w[m>>6]&=cands.w[m>>6]-1;
        bb b2=b; bb_set(&b2,m); bb f2,t2; scan(w,b2,&f2,&t2);
        qcs.push_back({m,bb_pop(f2)*1000+bb_pop(t2)*10});
    }
    std::sort(qcs.begin(),qcs.end(),[](const QC&a,const QC&b){return a.sc<b.sc;});
    int lim=std::min((int)qcs.size(),nfw==1?1:(g_in_repair?12:6));
    int ql=(nfw==1)?4:2;
    for (int i=0;i<lim;i++) {
        if (g_quiet_ms>0) g_quiet_deadline=std::chrono::steady_clock::now()+std::chrono::milliseconds(g_quiet_ms);
        if (uint32_t id=emit_quiet_block_node(b,w,BIT_CELL[qcs[i].m],ql); id!=UINT32_MAX) return id;
    }
    return UINT32_MAX;
}

int main(int argc, char **argv) {
    if (argc < 5) {
        fprintf(stderr,"usage: gkpc_shift_patch IN.gkpc DR DC OUT.gkpc [--override-w CELL] [--override-w1 CELL] [--start-child-w CELL] [--skip-root-fail] [--dump-fails PATH] [--max-depth D] [--node-budget B]\n");
        return 2;
    }
    const char *in_path=argv[1], *out_path=argv[4], *dump_path=nullptr;
    int g_dr=atoi(argv[2]), g_dc=atoi(argv[3]), override_w=-1, override_w1=-1, start_child_w=-1;
    bool skip_root_fail=false;
    for (int i=5;i<argc;i++) {
        if (!strcmp(argv[i],"--override-w")&&i+1<argc) override_w=atoi(argv[++i]);
        else if (!strcmp(argv[i],"--override-w1")&&i+1<argc) override_w1=atoi(argv[++i]);
        else if (!strcmp(argv[i],"--start-child-w")&&i+1<argc) start_child_w=atoi(argv[++i]);
        else if (!strcmp(argv[i],"--skip-root-fail")) skip_root_fail=true;
        else if (!strcmp(argv[i],"--dump-fails")&&i+1<argc) dump_path=argv[++i];
        else if (!strcmp(argv[i],"--max-depth")&&i+1<argc) g_max_depth=atoi(argv[++i]);
        else if (!strcmp(argv[i],"--node-budget")&&i+1<argc) g_node_budget=atoi(argv[++i]);
        else if (!strcmp(argv[i],"--max-rounds")&&i+1<argc) g_max_rounds=atoi(argv[++i]);
        else if (!strcmp(argv[i],"--patch-ms")&&i+1<argc) g_patch_ms=atoi(argv[++i]);
        else if (!strcmp(argv[i],"--quiet-ms")&&i+1<argc) g_quiet_ms=atoi(argv[++i]);
        else if (!strcmp(argv[i],"--dfpn-nodes")&&i+1<argc) g_dfpn_nodes=atoi(argv[++i]);
        else if (!strcmp(argv[i],"--dfpn-ms")&&i+1<argc) g_dfpn_ms=atoi(argv[++i]);
    }
    auto t0=std::chrono::steady_clock::now();
    init_tables(); init_sym_comp(); parse_gkpc(in_path);
    int start_orig_id = (int)orig_root_id;
    int start_orig_sym = orig_root_sym;
    if (start_child_w >= 0) {
        const Node &rn = orig_nodes[orig_root_id];
        if (rn.tag != 1) die("root not M node");
        // map start_child_w into root's local frame
        int lw = SYMT[SYM_INV[orig_root_sym]][start_child_w];
        bool found = false;
        for (const auto &e : rn.x) {
            if (e.cell == lw) {
                orig_root_black.push_back((uint8_t)SYMT[orig_root_sym][rn.move]);
                orig_root_white.push_back((uint8_t)start_child_w);
                start_orig_id = (int)e.child;
                start_orig_sym = SYM_COMP[orig_root_sym][e.sym];
                found = true;
                break;
            }
        }
        if (!found) die("start-child-w %d (local %d) not found in root x", start_child_w, lw);
    }
    bb rb=bb_zero(), rw=bb_zero();
    std::vector<uint8_t> new_rb, new_rw;
    for (uint8_t c:orig_root_black) {
        int sc=shift_cell(c,g_dr,g_dc); if (sc<0) die("root black OOB");
        bb_set(&rb,CELL_BIT[sc]); new_rb.push_back((uint8_t)sc);
    }
    for (size_t wi=0;wi<orig_root_white.size();wi++) {
        uint8_t c=orig_root_white[wi];
        int sc;
        if (wi==0 && override_w>=0) sc=override_w;
        else if (wi==1 && override_w1>=0) sc=override_w1;
        else sc=shift_cell(c,g_dr,g_dc);
        if (sc<0) die("root white OOB");
        if (bb_has(rb,CELL_BIT[sc])||bb_has(rw,CELL_BIT[sc])) die("root white %d collides",sc);
        bb_set(&rw,CELL_BIT[sc]); new_rw.push_back((uint8_t)sc);
    }
    bool any_ov = (override_w>=0 || override_w1>=0 || start_child_w>=0);
    int rdr,rdc; shift_delta_sym(SYM_INV[start_orig_sym],g_dr,g_dc,rdr,rdc);
    bb root_lb=map_bb(SYM_INV[start_orig_sym],rb), root_lw=map_bb(SYM_INV[start_orig_sym],rw);
    uint32_t new_root_id=get_or_create_clone((uint32_t)start_orig_id,rdr,rdc,root_lb,root_lw,any_ov);

    for (uint32_t cid=0;cid<out_nodes.size();cid++) {
        if (clone_done[cid]) continue;
        clone_done[cid]=1;
        uint32_t orig_id=clone_meta[cid].orig_id;
        int dr=clone_meta[cid].dr, dc=clone_meta[cid].dc;
        bb b=clone_b[cid], w=clone_w[cid];
        const Node &on=orig_nodes[orig_id];
        uint8_t tag=on.tag, bound=on.bound;
        if (tag==2) {
            int k=std::min((bound+1)/2,g_vcf_cap);
            if (!vcf(b,w,k)) {
                int vk=vcf_min_k(b,w,g_vcf_cap);
                if (vk>0) out_nodes[cid].bound=(uint8_t)(2*vk-1);
                else {
                    uint32_t sid=solve_black_pos(b,w);
                    if (sid!=UINT32_MAX) { out_nodes[cid]=out_nodes[sid]; st_patched++; }
                    else { st_fails++; g_fails.push_back({cid,orig_id,-1,b,w}); }
                }
            }
            continue;
        }
        if (tag==1) {
            int sm=shift_cell(on.move,dr,dc);
            if (sm<0 || bb_has(b,CELL_BIT[sm]) || bb_has(w,CELL_BIT[sm])) {
                uint32_t sid=solve_black_pos(b,w);
                if (sid!=UINT32_MAX) { out_nodes[cid]=out_nodes[sid]; st_patched++; }
                else { out_nodes[cid].x.clear(); st_fails++; g_fails.push_back({cid,orig_id,-2,b,w}); }
                continue;
            }
            out_nodes[cid].move=(uint8_t)sm;
            int m=CELL_BIT[sm];
            if (bb_has(five_points(b,w),m)) {
                out_nodes[cid].line.clear(); out_nodes[cid].defs.clear(); out_nodes[cid].x.clear();
                continue;
            }
            bb_set(&b,m);
            if (bb_any(five_points(w,b))) {
                uint32_t sid=solve_black_pos(clone_b[cid],w);
                if (sid!=UINT32_MAX) { out_nodes[cid]=out_nodes[sid]; st_patched++; }
                else { out_nodes[cid].x.clear(); st_fails++; g_fails.push_back({cid,orig_id,-4,clone_b[cid],w}); }
                continue;
            }
        }
        bb occ=bb_or(b,w);
        if (!bb_any(bb_andnot(ONBOARD,occ))) { out_nodes[cid].x.clear(); st_fails++; g_fails.push_back({cid,orig_id,-3,b,w}); continue; }
        // Shift line & templates safely
        std::vector<uint8_t> sline; bool have_line=!on.line.empty();
        if (have_line) {
            for (uint8_t c:on.line) { int sc=shift_cell(c,dr,dc); if (sc<0){have_line=false;sline.clear();break;} sline.push_back((uint8_t)sc); }
        }
        bb rel=bb_zero();
        int base_wb=(tag==1)?(int)bound-1:(int)bound, min_wb=base_wb;
        if (have_line) {
            int lk=line_eval(b,w,sline.data(),(int)sline.size(),&rel);
            if (!lk) { have_line=false; sline.clear(); }
            else min_wb=std::max(min_wb,2*lk+2);
        }
        out_nodes[cid].line=sline;
        std::vector<Tmpl> sdefs;
        for (const auto &dt:on.defs) { Tmpl so; if (shift_tmpl(dt,dr,dc,so)) sdefs.push_back(std::move(so)); }
        out_nodes[cid].defs=sdefs;

        // Build shifted explicit reply map
        int8_t is_xm[CELLS]; Entry xmap[CELLS]; memset(is_xm,0,sizeof is_xm);
        for (const auto &e:on.x) {
            int sc=shift_cell(e.cell,dr,dc);
            if (sc>=0) { is_xm[sc]=1; xmap[sc]=e; }
        }
        bb fb=five_points(b,w); int nfb=bb_pop(fb);
        int orig_kmax=std::min(base_wb/2,g_vcf_cap);
        std::vector<Entry> new_x; new_x.reserve(on.x.size()+4);
        for (int cell=0;cell<CELLS;cell++) {
            int bit=CELL_BIT[cell];
            if (bb_has(occ,bit)) continue;
            bb w2=w; bb_set(&w2,bit);
            if (is_xm[cell]) {
                Entry e=xmap[cell]; e.cell=(uint8_t)cell;
                int ndr,ndc; shift_delta_sym(SYM_INV[e.sym],dr,dc,ndr,ndc);
                bb cb=map_bb(SYM_INV[e.sym],b), cw=map_bb(SYM_INV[e.sym],w2);
                e.child=get_or_create_clone(e.child,ndr,ndc,cb,cw,any_ov);
                new_x.push_back(e); continue;
            }
            if (base_wb>=2&&(nfb>=2||(nfb==1&&!bb_has(fb,bit)))) continue;
            if (have_line&&!bb_has(rel,bit)) continue;
            if (vcf_after(b,w,bit,orig_kmax)) continue;
            bool ok=false; for (size_t i=0;i<sdefs.size()&&!ok;i++) ok=default_ok(b,w,bit,sdefs[i],base_wb)!=0;
            if (ok) continue;
            int vk=vcf_min_k(b,w2,g_vcf_cap);
            if (vk>0) { min_wb=std::max(min_wb,2*vk); st_vcf++; continue; }
            uint32_t pc=solve_black_pos(b,w2);
            if (pc==UINT32_MAX) {
                bb fw2=five_points(w2,b);
                if (bb_pop(fw2)==1) {
                    if (g_quiet_ms>0) g_quiet_deadline=std::chrono::steady_clock::now()+std::chrono::milliseconds(g_quiet_ms);
                    pc=emit_quiet_block_node(b,w2,BIT_CELL[bb_first(fw2)],4);
                }
            }
            if (pc!=UINT32_MAX) { st_patched++; new_x.push_back({(uint8_t)cell,pc,0}); }
            else { st_fails++; g_fails.push_back({cid,orig_id,cell,b,w2}); }
        }
        out_nodes[cid].x=std::move(new_x);
        int nbnd=(tag==1)?min_wb+1:min_wb;
        if (nbnd>out_nodes[cid].bound) out_nodes[cid].bound=(uint8_t)std::min(nbnd,MAX_BOUND);
    }

    // Parent repair loop
    auto compute_reach=[&](){
        std::vector<uint8_t> r(out_nodes.size(),0);
        std::vector<uint32_t> stk={new_root_id}; r[new_root_id]=1;
        while (!stk.empty()) { uint32_t u=stk.back(); stk.pop_back(); for (auto &e:out_nodes[u].x) if (e.child<r.size()&&!r[e.child]){r[e.child]=1;stk.push_back(e.child);} }
        return r;
    };
    if (!g_fails.empty()) {
        std::vector<uint32_t> frontier;
        for (int round=0;round<g_max_rounds;round++) {
            auto reach=compute_reach();
            std::vector<uint8_t> is_f(out_nodes.size(),0); std::vector<SolverFail> lf;
            for (auto &f:g_fails) if (f.out_id<reach.size()&&reach[f.out_id]) { is_f[f.out_id]=1; lf.push_back(f); }
            g_fails=std::move(lf); if (g_fails.empty()) { st_fails=0; break; }
            std::vector<std::vector<uint32_t>> par(out_nodes.size());
            for (uint32_t u=0;u<out_nodes.size();u++) if (reach[u]) for (auto &e:out_nodes[u].x) par[e.child].push_back(u);
            if (frontier.empty()) {
                std::vector<uint8_t> sf(out_nodes.size(),0);
                for (auto &f:g_fails) {
                    if (!sf[f.out_id]){sf[f.out_id]=1;frontier.push_back(f.out_id);}
                    for (uint32_t p:par[f.out_id]) if (!sf[p]){sf[p]=1;frontier.push_back(p);}
                }
            }
            g_in_repair = (frontier.size() <= 40);
            uint32_t fixed=0; std::vector<uint8_t> rep(out_nodes.size(),0);
            for (uint32_t tid:frontier) {
                if ((tid==new_root_id && new_rw.size()<2)||clone_is_new[tid]||out_nodes[tid].tag!=1) continue;
                uint32_t sid=solve_black_pos(clone_b[tid],clone_w[tid]);
                if (sid==UINT32_MAX && g_in_repair) sid=dfpn_solve_to_gkpc(clone_b[tid],clone_w[tid],g_dfpn_nodes,g_dfpn_ms);
                if (sid==UINT32_MAX) sid=try_quiet_block(clone_b[tid],clone_w[tid]);
                if (sid!=UINT32_MAX) { out_nodes[tid]=out_nodes[sid]; rep[tid]=1; fixed++; st_patched++; }
            }
            std::vector<SolverFail> kept;
            for (auto &f:g_fails) {
                if (rep[f.out_id]) continue;
                bool rescued = false;
                if (g_fails.size() <= 40 && f.wcell >= 0 && out_nodes[f.out_id].tag == 1) {
                    uint32_t sid = solve_black_pos(f.b, f.w);
                    if (sid == UINT32_MAX && g_in_repair) sid = dfpn_solve_to_gkpc(f.b, f.w, g_dfpn_nodes, g_dfpn_ms);
                    if (sid == UINT32_MAX) sid = try_quiet_block(f.b, f.w);
                    if (sid != UINT32_MAX) {
                        auto &xs = out_nodes[f.out_id].x;
                        xs.push_back({(uint8_t)f.wcell, sid, 0});
                        std::sort(xs.begin(), xs.end(), [](const Entry &a, const Entry &b) { return a.cell < b.cell; });
                        fixed++; st_patched++; rescued = true;
                    }
                }
                if (!rescued) kept.push_back(f);
            }
            g_in_repair = false;
            g_fails=std::move(kept);
            printf("  [repair round %d] targets=%zu fixed=%u remaining=%zu\n",round+1,frontier.size(),fixed,g_fails.size());
            if (!fixed) {
                std::vector<uint32_t> nf; std::vector<uint8_t> snf(out_nodes.size(),0);
                for (uint32_t id:frontier) for (uint32_t p:par[id]) if (!snf[p]&&!clone_is_new[p]){snf[p]=1;nf.push_back(p);}
                if (nf.empty()) break; frontier=std::move(nf);
            } else frontier.clear();
        }
        auto reach=compute_reach(); std::vector<SolverFail> lf;
        for (auto &f:g_fails) if (f.out_id<reach.size()&&reach[f.out_id]) lf.push_back(f);
        g_fails=std::move(lf); st_fails=g_fails.size();
    }

    // Bottom-up bound propagation
    for (int it=0;it<250;it++) {
        bool ch=false;
        for (uint32_t id=0;id<out_nodes.size();id++) {
            Node &n=out_nodes[id]; if (n.tag==2) continue;
            int add=(n.tag==1)?2:1, mx=n.bound;
            for (auto &e:n.x) mx=std::max(mx,(int)out_nodes[e.child].bound+add);
            if (mx>MAX_BOUND) { st_fails++; break; }
            if (mx>n.bound) { n.bound=(uint8_t)mx; ch=true; }
        }
        if (!ch) break;
    }

    double dt=std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count();
    printf("SHIFT_PATCH %s (%d,%d) ov=%d: %.2fs | clones=%llu new=%llu vcf12=%llu patched=%llu FAILS=%llu\n",
           in_path,g_dr,g_dc,override_w,dt,(unsigned long long)st_clones,(unsigned long long)st_new,
           (unsigned long long)st_vcf,(unsigned long long)st_patched,(unsigned long long)st_fails);
    if (dump_path && !g_fails.empty()) {
        if (FILE *df=fopen(dump_path,"w")) {
            for (auto &f:g_fails) {
                fprintf(df,"FAIL orig=%u out=%u wcell=%d\nB:",f.orig_id,f.out_id,f.wcell);
                for (int c=0;c<CELLS;c++) if (bb_has(f.b,CELL_BIT[c])) fprintf(df," %s",label(c).c_str());
                fprintf(df,"\nW:");
                for (int c=0;c<CELLS;c++) if (bb_has(f.w,CELL_BIT[c])) fprintf(df," %s",label(c).c_str());
                fprintf(df,"\n");
            }
            fclose(df);
        }
    }
    if (st_fails) {
        bool only_root = skip_root_fail;
        if (only_root) {
            for (const auto &f : g_fails) if (f.out_id != new_root_id) { only_root = false; break; }
        }
        if (!only_root) { printf("INCOMPLETE %llu\n",(unsigned long long)st_fails); return 1; }
        printf("SKIP_ROOT_FAIL: writing partial base cert missing %llu root edges\n",(unsigned long long)st_fails);
    }

    auto reach=compute_reach();
    std::vector<uint32_t> remap(out_nodes.size(),UINT32_MAX); uint32_t fnc=0;
    for (uint32_t i=0;i<out_nodes.size();i++) if (reach[i]) remap[i]=fnc++;
    std::vector<uint8_t> buf; buf.reserve(6*1024*1024);
    wr_u8(buf,'G'); wr_u8(buf,'K'); wr_u8(buf,'P'); wr_u8(buf,'C');
    wr_u8(buf,1); wr_u8(buf,SIZE); wr_u8(buf,0); wr_u8(buf,(uint8_t)g_vcf_cap);
    wr_u32(buf,fnc); wr_u32(buf,remap[new_root_id]); wr_u8(buf,(uint8_t)start_orig_sym);
    wr_u8(buf,(uint8_t)new_rb.size()); for (uint8_t c:new_rb) wr_u8(buf,c);
    wr_u8(buf,(uint8_t)new_rw.size()); for (uint8_t c:new_rw) wr_u8(buf,c);
    for (uint32_t i=0;i<out_nodes.size();i++) {
        if (!reach[i]) continue;
        const Node &n=out_nodes[i];
        wr_u8(buf,n.tag); wr_u8(buf,n.bound);
        if (n.tag==2) continue;
        if (n.tag==1) wr_u8(buf,n.move);
        wr_line(buf,n.line); wr_tmpls(buf,n.defs);
        wr_u8(buf,(uint8_t)n.x.size());
        for (auto &e:n.x) { wr_u8(buf,e.cell); wr_varint(buf,((uint64_t)remap[e.child]<<3)|e.sym); }
    }
    FILE *of=fopen(out_path,"wb"); if (!of) die("cannot write %s",out_path);
    if (fwrite(buf.data(),1,buf.size(),of)!=buf.size()) die("write err");
    fclose(of);
    printf("WROTE %s (%zu bytes, %u nodes, root_bound=%d)\n",out_path,buf.size(),fnc,out_nodes[new_root_id].bound);
    return 0;
}
