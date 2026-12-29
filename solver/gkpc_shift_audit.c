/*
 * Audit shifting a v2.2 H8 certificate by (dr, dc) to prove BlackWin 15 (7+dr, 7+dc).
 * Counts exact failures: OOB moves/lines/defs, sympos mismatches, line/vcf/def/undischarged.
 * Based on Peixu Yan's v2.2 C checker (MIT license).
 *
 * Build: clang -O3 -mcpu=native -std=gnu11 -o gkpc_shift_audit gkpc_shift_audit.c
 * Usage: gkpc_shift_audit CERT.gkpc DR DC
 */
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define SIZE 15
#define CELLS 225
#define MAX_VCF_CAP 12
#define MAX_LINE 32
#define MAX_DEFAULTS 4
#define MAX_DEF_DEPTH 4
#define MAX_BOUND 225

typedef struct { uint64_t w[4]; } bb;
static inline bb bb_zero(void) { bb r = {{0,0,0,0}}; return r; }
static inline bb bb_and(bb a, bb b) { for (int i=0;i<4;i++) a.w[i]&=b.w[i]; return a; }
static inline bb bb_or(bb a, bb b) { for (int i=0;i<4;i++) a.w[i]|=b.w[i]; return a; }
static inline bb bb_xor(bb a, bb b) { for (int i=0;i<4;i++) a.w[i]^=b.w[i]; return a; }
static inline bb bb_andnot(bb a, bb b) { for (int i=0;i<4;i++) a.w[i]&=~b.w[i]; return a; }
static inline int bb_any(bb a) { return (a.w[0]|a.w[1]|a.w[2]|a.w[3])!=0; }
static inline int bb_eq(bb a, bb b) { return !bb_any(bb_xor(a,b)); }
static inline int bb_pop(bb a) {
    return __builtin_popcountll(a.w[0])+__builtin_popcountll(a.w[1])+
           __builtin_popcountll(a.w[2])+__builtin_popcountll(a.w[3]);
}
static inline int bb_has(bb a, int bit) { return (int)((a.w[bit>>6]>>(bit&63))&1); }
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
static int g_dr, g_dc;
static int g_oob_move=0, g_oob_line=0, g_line_fail=0, g_wfive=0, g_vcf_fail=0, g_undisch=0, g_sympos=0;

static void init_tables(void) {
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

static void scan(bb own, bb opp, bb *fives, bb *fours) {
    bb f=bb_zero(), t=bb_zero();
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
        bb eq4=bb_and(live,bb_andnot(bb_andnot(quad,ones),twos));
        bb eq3=bb_and(live,bb_andnot(bb_and(ones,twos),quad));
        for (int i=0;i<5;i++) { f=bb_or(f,bb_shl(eq4,i*s)); t=bb_or(t,bb_shl(eq3,i*s)); }
    }
    bb empty=bb_andnot(bb_andnot(ONBOARD,own),opp);
    if (fives) *fives=bb_and(f,empty);
    if (fours) *fours=bb_and(t,empty);
}
static bb five_points(bb own, bb opp) { bb f; scan(own,opp,&f,NULL); return f; }

typedef struct { bb b,w; int8_t lo_true,hi_false; uint8_t used; } memo_t;
#define MEMO_BITS 20
static memo_t *memo;
static uint64_t pos_hash(bb b, bb w) {
    uint64_t h=0x9E3779B97F4A7C15ULL;
    for (int i=0;i<4;i++) {
        h^=b.w[i]+0x632BE59BD9B4E019ULL+(h<<6)+(h>>2);
        h^=w.w[i]*0xC2B2AE3D27D4EB4FULL+(h<<6)+(h>>2);
    }
    h^=h>>31; h*=0x94D049BB133111EBULL; return h^(h>>29);
}
static int vcf(bb b, bb w, int k) {
    if (k<=0) return 0;
    bb fb, quads; scan(b,w,&fb,&quads);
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

typedef struct { uint8_t cell; uint32_t child; uint8_t sym; } entry_t;
typedef struct { uint8_t tag,bound,move,line_len,n_def; uint32_t line_off,x_off,x_len,def_off; } node_t;
typedef struct { uint8_t move,line_len,n_sub; uint32_t line_off,sub_off; } tmpl_t;

static const uint8_t *data; static size_t data_len, rpos;
static node_t *nodes; static uint32_t node_count, root_id;
static int root_sym, root_nb, root_nw, vcf_cap;
static uint8_t root_black[256], root_white[256];
static uint8_t *line_pool; static size_t line_used, line_cap;
static entry_t *x_pool; static size_t x_used, x_cap;
static tmpl_t *t_pool; static size_t t_used, t_cap;

static uint8_t rd_u8(void) { return data[rpos++]; }
static uint32_t rd_u32(void) { uint32_t v=0; for (int i=0;i<4;i++) v|=(uint32_t)rd_u8()<<(8*i); return v; }
static uint64_t rd_varint(void) {
    uint64_t v=0; int sh=0;
    for (;;) { uint8_t b=rd_u8(); v|=(uint64_t)(b&0x7F)<<sh; if (!(b&0x80)) return v; sh+=7; }
}
static uint8_t rd_line(uint32_t *off) {
    uint8_t n=rd_u8();
    while (line_used+n>line_cap) { line_cap*=2; line_pool=realloc(line_pool,line_cap); }
    *off=(uint32_t)line_used;
    for (int i=0;i<n;i++) line_pool[line_used++]=rd_u8();
    return n;
}
static uint32_t t_alloc(int n) {
    while (t_used+n>t_cap) { t_cap=t_cap?2*t_cap:1024; t_pool=realloc(t_pool,t_cap*sizeof*t_pool); }
    uint32_t o=(uint32_t)t_used; t_used+=n; return o;
}
static uint8_t rd_tmpls(uint32_t *off) {
    uint8_t n=rd_u8(); *off=t_alloc(n);
    for (int i=0;i<n;i++) {
        uint8_t mv=rd_u8(); uint32_t loff; uint8_t ll=rd_line(&loff); uint32_t soff; uint8_t ns=rd_tmpls(&soff);
        t_pool[*off+i]=(tmpl_t){mv,ll,ns,loff,soff};
    }
    return n;
}
static void parse(void) {
    rpos+=7; vcf_cap=rd_u8(); node_count=rd_u32(); root_id=rd_u32(); root_sym=rd_u8();
    root_nb=rd_u8(); for (int i=0;i<root_nb;i++) root_black[i]=rd_u8();
    root_nw=rd_u8(); for (int i=0;i<root_nw;i++) root_white[i]=rd_u8();
    nodes=malloc(node_count*sizeof*nodes);
    line_cap=4096; line_pool=malloc(line_cap);
    x_cap=4096; x_pool=malloc(x_cap*sizeof*x_pool);
    for (uint32_t id=0;id<node_count;id++) {
        node_t *n=&nodes[id]; memset(n,0,sizeof*n);
        n->tag=rd_u8(); n->bound=rd_u8();
        if (n->tag==2) continue;
        if (n->tag==1) n->move=rd_u8();
        n->line_len=rd_line(&n->line_off);
        n->n_def=rd_tmpls(&n->def_off);
        int cnt=rd_u8(); n->x_off=(uint32_t)x_used; n->x_len=cnt;
        for (int i=0;i<cnt;i++) {
            uint8_t wc=rd_u8(); uint64_t ref=rd_varint();
            if (x_used==x_cap) { x_cap*=2; x_pool=realloc(x_pool,x_cap*sizeof*x_pool); }
            x_pool[x_used++]=(entry_t){wc,(uint32_t)(ref>>3),(uint8_t)(ref&7)};
        }
    }
}

/* Shift a cell c in local frame by (lr, lc). Returns -1 if OOB. */
static inline int shift_cell(int c, int dr, int dc) {
    int r = c / SIZE + dr, col = c % SIZE + dc;
    if (r < 0 || r >= SIZE || col < 0 || col >= SIZE) return -1;
    return r * SIZE + col;
}
static inline int shift_delta_sym(int s, int dr, int dc, int *odr, int *odc) {
    /* Apply linear part of symmetry s to vector (dr, dc) */
    switch (s) {
        case 0: *odr=dr; *odc=dc; break;
        case 1: *odr=dc; *odc=-dr; break;
        case 2: *odr=-dr; *odc=-dc; break;
        case 3: *odr=-dc; *odc=dr; break;
        case 4: *odr=dr; *odc=-dc; break;
        case 5: *odr=-dr; *odc=dc; break;
        case 6: *odr=dc; *odc=dr; break;
        case 7: *odr=-dc; *odc=-dr; break;
    }
    return 0;
}

static int line_eval(bb b, bb w, const uint8_t *line, int k, int dr, int dc, bb *rel, int *oob) {
    *rel=bb_zero();
    for (int i=0;i<k;i++) {
        int sc=shift_cell(line[i],dr,dc);
        if (sc<0) { *oob=1; return 0; }
        int m=CELL_BIT[sc];
        if (bb_has(b,m)||bb_has(w,m)) return 0;
        bb fw,tw; scan(w,b,&fw,&tw);
        bb mm=bb_zero(); bb_set(&mm,m);
        if (bb_any(bb_andnot(fw,mm))) return 0;
        if (bb_has(five_points(b,w),m)) return 0;
        *rel=bb_or(bb_or(*rel,tw),mm);
        bb_set(&b,m);
        bb f=five_points(b,w);
        if (!bb_any(f) || bb_any(five_points(w,b))) return 0;
        if (i<k-1) {
            if (bb_pop(f)!=1) return 0;
            *rel=bb_or(*rel,f); w=bb_or(w,f);
        } else {
            if (bb_pop(f)<2) return 0;
            *rel=bb_or(*rel,f);
        }
    }
    return k;
}

static int default_ok(bb b, bb w, int wbit, const tmpl_t *t, int budget, int dr, int dc) {
    int sd=shift_cell(t->move,dr,dc);
    if (sd<0 || budget<2) return 0;
    int d=CELL_BIT[sd];
    if (d==wbit||bb_has(b,d)||bb_has(w,d)) return 0;
    bb_set(&w,wbit);
    if (bb_has(five_points(b,w),d)) return 1;
    bb_set(&b,d);
    if (bb_any(five_points(w,b))) return 0;
    int inner=budget-2;
    bb rel=bb_zero();
    if (t->line_len) {
        int oob=0;
        int k=line_eval(b,w,line_pool+t->line_off,t->line_len,dr,dc,&rel,&oob);
        if (!k || 2*k+2>inner) return 0;
    }
    bb empty=bb_andnot(ONBOARD,bb_or(b,w));
    if (!bb_any(empty)) return 0;
    bb fb=five_points(b,w); int nfb=bb_pop(fb);
    int kmax=inner/2<vcf_cap?inner/2:vcf_cap;
    while (bb_any(empty)) {
        int v=bb_first(empty); empty.w[v>>6]&=empty.w[v>>6]-1;
        if (inner>=2&&(nfb>=2||(nfb==1&&!bb_has(fb,v)))) continue;
        if (t->line_len&&!bb_has(rel,v)) continue;
        if (kmax>=2) { bb w2=w; bb_set(&w2,v); if (vcf(b,w2,kmax)) continue; }
        int ok=0;
        for (int i=0;i<t->n_sub&&!ok;i++) ok=default_ok(b,w,v,&t_pool[t->sub_off+i],inner,dr,dc);
        if (!ok) return 0;
    }
    return 1;
}

static uint8_t *seen;
static uint64_t tot_nodes=0, tot_replies=0;
static void visit(uint32_t id, int sym, bb ab, bb aw, int dr, int dc);

static bb map_bb(int s, bb x) {
    bb r=bb_zero();
    while (bb_any(x)) { int bit=bb_first(x); x.w[bit>>6]&=x.w[bit>>6]-1; bb_set(&r,CELL_BIT[SYMT[s][BIT_CELL[bit]]]); }
    return r;
}

static void white_part(uint32_t id, bb b, bb w, int budget, const node_t *n, int dr, int dc) {
    bb occ=bb_or(b,w);
    if (bb_any(five_points(w,b))) { g_wfive++; return; }
    bb rel=bb_zero(); int have_line=n->line_len>0;
    if (have_line) {
        int oob=0;
        int k=line_eval(b,w,line_pool+n->line_off,n->line_len,dr,dc,&rel,&oob);
        if (!k) { if (oob) g_oob_line++; else g_line_fail++; have_line=0; }
    }
    bb fb=five_points(b,w); int nfb=bb_pop(fb);
    int kmax=budget/2<vcf_cap?budget/2:vcf_cap;
    /* Map explicit replies into shifted coords, sorted or looked up */
    int8_t is_x_map[CELLS]; uint32_t x_idx[CELLS];
    memset(is_x_map,0,sizeof is_x_map);
    for (uint32_t i=0;i<n->x_len;i++) {
        int sc=shift_cell(x_pool[n->x_off+i].cell,dr,dc);
        if (sc>=0) { is_x_map[sc]=1; x_idx[sc]=n->x_off+i; }
    }
    for (int cell=0;cell<CELLS;cell++) {
        int bit=CELL_BIT[cell];
        if (bb_has(occ,bit)) continue;
        tot_replies++;
        bb w2=w; bb_set(&w2,bit);
        if (is_x_map[cell]) {
            const entry_t *e=&x_pool[x_idx[cell]];
            int ndr,ndc; shift_delta_sym(SYM_INV[e->sym],dr,dc,&ndr,&ndc);
            visit(e->child,e->sym,b,w2,ndr,ndc);
            continue;
        }
        if (budget>=2&&(nfb>=2||(nfb==1&&!bb_has(fb,bit)))) continue;
        if (have_line&&!bb_has(rel,bit)) continue;
        if (kmax>=2 && vcf(b,w2,kmax)) continue;
        int ok=0;
        for (int i=0;i<n->n_def&&!ok;i++) ok=default_ok(b,w,bit,&t_pool[n->def_off+i],budget,dr,dc);
        if (!ok) g_undisch++;
    }
}

static void visit(uint32_t id, int sym, bb ab, bb aw, int dr, int dc) {
    if (seen[id]) return;
    seen[id]=1; tot_nodes++;
    int inv=SYM_INV[sym];
    bb lb=map_bb(inv,ab), lw=map_bb(inv,aw);
    const node_t *n=&nodes[id];
    if (n->tag==2) {
        int k=(n->bound+1)/2<vcf_cap?(n->bound+1)/2:vcf_cap;
        if (!vcf(lb,lw,k)) g_vcf_fail++;
        return;
    }
    if (n->tag==3) { white_part(id,lb,lw,n->bound,n,dr,dc); return; }
    int sm=shift_cell(n->move,dr,dc);
    if (sm<0) { g_oob_move++; return; }
    int m=CELL_BIT[sm];
    if (bb_has(lb,m)||bb_has(lw,m)) { g_oob_move++; return; }
    if (bb_has(five_points(lb,lw),m)) return;
    bb_set(&lb,m);
    white_part(id,lb,lw,n->bound-1,n,dr,dc);
}

int main(int argc, char **argv) {
    if (argc!=4) { fprintf(stderr,"usage: gkpc_shift_audit CERT.gkpc DR DC\n"); return 2; }
    g_dr=atoi(argv[2]); g_dc=atoi(argv[3]);
    FILE *fp=fopen(argv[1],"rb"); if (!fp) { perror(argv[1]); return 2; }
    fseek(fp,0,SEEK_END); long sz=ftell(fp); fseek(fp,0,SEEK_SET);
    uint8_t *buf=malloc(sz); fread(buf,1,sz,fp); fclose(fp);
    data=buf; data_len=sz; rpos=0;
    init_tables(); parse();
    bb rb=bb_zero(), rw=bb_zero();
    for (int i=0;i<root_nb;i++) { int sc=shift_cell(root_black[i],g_dr,g_dc); if (sc<0) { printf("ROOT_OOB\n"); return 1; } bb_set(&rb,CELL_BIT[sc]); }
    for (int i=0;i<root_nw;i++) { int sc=shift_cell(root_white[i],g_dr,g_dc); if (sc<0) { printf("ROOT_OOB\n"); return 1; } bb_set(&rw,CELL_BIT[sc]); }
    memo=calloc(1u<<MEMO_BITS,sizeof*memo);
    seen=calloc(node_count,1);
    int ndr,ndc; shift_delta_sym(SYM_INV[root_sym],g_dr,g_dc,&ndr,&ndc);
    visit(root_id,root_sym,rb,rw,ndr,ndc);
    int tot=g_oob_move+g_oob_line+g_line_fail+g_wfive+g_vcf_fail+g_undisch;
    printf("SHIFT (%d,%d) nodes=%llu replies=%llu | total=%d oob_mv=%d oob_ln=%d ln=%d w5=%d vcf=%d undisch=%d (%.4f%%)\n",
           g_dr,g_dc,(unsigned long long)tot_nodes,(unsigned long long)tot_replies,
           tot,g_oob_move,g_oob_line,g_line_fail,g_wfive,g_vcf_fail,g_undisch,
           tot_replies?100.0*tot/tot_replies:0.0);
    return 0;
}
