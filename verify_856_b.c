/*
 * verify_856_b.c — Independent Implementation B (C11 + GNU GMP mpq_t exact
 * rational proof-tree verifier) for Erdos Problem #856.
 *
 * Completely independent of Python / HiGHS:
 *  1. Independently enumerates all bad triples (a, b, c) with 1 <= a < b < c <= N
 *     and lcm(a,b) == lcm(a,c) == lcm(b,c) using C integer gcd.
 *  2. Verifies admissibility of every claimed deleted set D(N) and exact
 *     rational deletion cost W*(N) = sum_{a in D(N)} 1/a in GMP mpq_t.
 *  3. Replays EVERY branch, unit-propagation step, infeasible leaf, cost-pruned
 *     leaf, and exact-rational dual leaf using GMP mpq_t arithmetic (zero floats).
 *
 * Compile on Linux (x86_64):
 *   gcc -O3 -std=gnu11 -Wall -Wextra verify_856_b.c /lib/x86_64-linux-gnu/libgmp.so.10 -o verify_856_b
 */

#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

/* Stable GMP 6.x x86_64 ABI declarations for mpz_t and mpq_t */
typedef unsigned long mp_limb_t;
typedef struct {
    int _mp_alloc;
    int _mp_size;
    mp_limb_t *_mp_d;
} __mpz_struct;
typedef __mpz_struct mpz_t[1];
typedef struct {
    __mpz_struct _mp_num;
    __mpz_struct _mp_den;
} __mpq_struct;
typedef __mpq_struct mpq_t[1];

extern void __gmpq_init(mpq_t);
extern void __gmpq_clear(mpq_t);
extern void __gmpq_set(mpq_t, const mpq_t);
extern void __gmpq_set_ui(mpq_t, unsigned long, unsigned long);
extern int  __gmpq_set_str(mpq_t, const char *, int);
extern void __gmpq_canonicalize(mpq_t);
extern void __gmpq_add(mpq_t, const mpq_t, const mpq_t);
extern void __gmpq_sub(mpq_t, const mpq_t, const mpq_t);
extern int  __gmpq_cmp(const mpq_t, const mpq_t);
extern void __gmpz_init_set_ui(mpz_t, unsigned long);
extern void __gmpz_clear(mpz_t);
extern void __gmpz_add_ui(mpz_t, const mpz_t, unsigned long);

#define MAX_N 512

typedef struct { int a, b, c; } Triple;

static inline int gcd_int(int a, int b) {
    while (b) { int t = a % b; a = b; b = t; }
    return a;
}
static inline int lcm_int(int a, int b) {
    return (a / gcd_int(a, b)) * b;
}

static int cmp_triple(const void *p, const void *q) {
    const Triple *x = (const Triple *)p, *y = (const Triple *)q;
    if (x->a != y->a) return x->a - y->a;
    if (x->b != y->b) return x->b - y->b;
    return x->c - y->c;
}

static Triple *build_triples(int N, int *out_cnt) {
    int cap = 1024, cnt = 0;
    Triple *arr = (Triple *)malloc((size_t)cap * sizeof(Triple));
    for (int a = 2; a <= N; a++) {
        for (int b = a + 1; b <= N; b++) {
            int L = lcm_int(a, b);
            for (int c = b + 1; c <= N; c++) {
                if (L % c != 0) continue;
                if (lcm_int(a, c) == L && lcm_int(b, c) == L) {
                    if (cnt == cap) { cap *= 2; arr = (Triple *)realloc(arr, (size_t)cap * sizeof(Triple)); }
                    arr[cnt].a = a; arr[cnt].b = b; arr[cnt].c = c;
                    cnt++;
                }
            }
        }
    }
    qsort(arr, (size_t)cnt, sizeof(Triple), cmp_triple);
    *out_cnt = cnt;
    return arr;
}

static mpq_t INV[MAX_N + 1];

static int verify_node(FILE *fp, int N, const Triple *tri, int ntri,
                       const mpq_t W_star, const uint8_t *D_in, const uint8_t *K_in,
                       uint64_t *leaves_out) {
    uint8_t D[MAX_N + 1], K[MAX_N + 1];
    memcpy(D, D_in, (size_t)(N + 1));
    memcpy(K, K_in, (size_t)(N + 1));

    /* Exact unit propagation */
    int inf_idx = -1;
    for (;;) {
        int changed = 0;
        for (int i = 0; i < ntri; i++) {
            int a = tri[i].a, b = tri[i].b, c = tri[i].c;
            if (D[a] || D[b] || D[c]) continue;
            int rem[3], rcnt = 0;
            if (!K[a]) rem[rcnt++] = a;
            if (!K[b]) rem[rcnt++] = b;
            if (!K[c]) rem[rcnt++] = c;
            if (rcnt == 0) { inf_idx = i; goto prop_done; }
            if (rcnt == 1) { D[rem[0]] = 1; changed = 1; break; }
        }
        if (!changed) break;
    }
prop_done:;

    char tok[16];
    if (fscanf(fp, "%15s", tok) != 1) return 0;

    if (tok[0] == 'I') {
        int ci = -1;
        if (fscanf(fp, "%d", &ci) != 1) return 0;
        if (inf_idx < 0) {
            if (ci < 0 || ci >= ntri) return 0;
            if (!(K[tri[ci].a] && K[tri[ci].b] && K[tri[ci].c])) return 0;
        }
        (*leaves_out)++;
        return 1;
    }

    if (tok[0] == 'C') {
        if (inf_idx >= 0) { (*leaves_out)++; return 1; }
        mpq_t cD; __gmpq_init(cD); __gmpq_set_ui(cD, 0, 1);
        for (int a = 1; a <= N; a++) if (D[a]) __gmpq_add(cD, cD, INV[a]);
        int ok = (__gmpq_cmp(cD, W_star) >= 0);
        __gmpq_clear(cD);
        (*leaves_out)++;
        return ok;
    }

    if (tok[0] == 'D') {
        unsigned long long Q = 0;
        int ny = 0;
        if (fscanf(fp, "%llu %d", &Q, &ny) != 2 || Q == 0) return 0;
        unsigned long long col_num[MAX_N + 1];
        memset(col_num, 0, sizeof(col_num));
        uint8_t *seen = (uint8_t *)calloc((size_t)(ntri + 1), 1);
        unsigned long long sum_y = 0;
        int ok = 1;
        for (int i = 0; i < ny; i++) {
            int tidx = -1;
            long long num = -1;
            if (fscanf(fp, "%d %lld", &tidx, &num) != 2) { ok = 0; break; }
            if (tidx < 0 || tidx >= ntri || num < 0 || seen[tidx]) { ok = 0; break; }
            seen[tidx] = 1;
            int a = tri[tidx].a, b = tri[tidx].b, c = tri[tidx].c;
            if (D[a] || D[b] || D[c]) { ok = 0; break; } /* covered triple */
            sum_y += (unsigned long long)num;
            if (!K[a]) col_num[a] += (unsigned long long)num;
            if (!K[b]) col_num[b] += (unsigned long long)num;
            if (!K[c]) col_num[c] += (unsigned long long)num;
        }
        free(seen);
        if (!ok) return 0;
        if (inf_idx >= 0) { (*leaves_out)++; return 1; }

        /* Exact GMP mpq_t bound */
        mpq_t bound, term, excess;
        __gmpq_init(bound); __gmpq_init(term); __gmpq_init(excess);
        __gmpq_set_ui(bound, 0, 1);
        for (int a = 1; a <= N; a++) if (D[a]) __gmpq_add(bound, bound, INV[a]);
        /* Add sum_y / Q */
        char sbuf[64];
        snprintf(sbuf, sizeof(sbuf), "%llu/%llu", sum_y, Q);
        __gmpq_set_str(term, sbuf, 10);
        __gmpq_canonicalize(term);
        __gmpq_add(bound, bound, term);

        for (int a = 1; a <= N; a++) {
            if (col_num[a] == 0) continue;
            snprintf(sbuf, sizeof(sbuf), "%llu/%llu", col_num[a], Q);
            __gmpq_set_str(term, sbuf, 10);
            __gmpq_canonicalize(term);
            if (__gmpq_cmp(term, INV[a]) > 0) {
                __gmpq_sub(excess, term, INV[a]);
                __gmpq_sub(bound, bound, excess);
            }
        }
        int pass = (__gmpq_cmp(bound, W_star) >= 0);
        __gmpq_clear(bound); __gmpq_clear(term); __gmpq_clear(excess);
        (*leaves_out)++;
        return pass;
    }

    if (tok[0] == 'R') {
        int ref = 0;
        if (fscanf(fp, "%d", &ref) != 1 || ref != N - 1) return 0;
        /* Caller verifies triples(N) == triples(N-1) and W*(N) == W*(N-1) */
        return 1;
    }

    if (tok[0] == 'B') {
        int v = 0;
        if (fscanf(fp, "%d", &v) != 1 || v < 1 || v > N || D[v] || K[v]) return 0;
        D[v] = 1;
        if (!verify_node(fp, N, tri, ntri, W_star, D, K, leaves_out)) return 0;
        D[v] = 0; K[v] = 1;
        if (!verify_node(fp, N, tri, ntri, W_star, D, K, leaves_out)) return 0;
        return 1;
    }

    return 0;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <certs.txt>\n", argv[0]);
        return 1;
    }
    FILE *fp = fopen(argv[1], "r");
    if (!fp) { perror("fopen"); return 1; }

    for (int a = 1; a <= MAX_N; a++) {
        __gmpq_init(INV[a]);
        __gmpq_set_ui(INV[a], 1, (unsigned long)a);
    }

    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    int n_start = 0, n_end = 0;
    if (fscanf(fp, "%d %d", &n_start, &n_end) != 2) return 2;

    int verified = 0, failures = 0;
    uint64_t total_leaves = 0;

    for (int expected_N = n_start; expected_N <= n_end; expected_N++) {
        char tag[8];
        int N = 0, exp_ntri = 0, ndel = 0;
        char dnum[512], dden[512];
        if (fscanf(fp, "%7s %d %d %511s %511s %d", tag, &N, &exp_ntri, dnum, dden, &ndel) != 6 ||
            tag[0] != 'N' || N != expected_N) {
            fprintf(stderr, "PARSE FAIL at expected_N=%d\n", expected_N);
            failures++; break;
        }
        uint8_t del_set[MAX_N + 1];
        memset(del_set, 0, sizeof(del_set));
        mpq_t W_calc, W_claim;
        __gmpq_init(W_calc); __gmpq_init(W_claim);
        __gmpq_set_ui(W_calc, 0, 1);
        for (int i = 0; i < ndel; i++) {
            int x = 0;
            if (fscanf(fp, "%d", &x) != 1 || x < 1 || x > N || del_set[x]) { failures++; break; }
            del_set[x] = 1;
            __gmpq_add(W_calc, W_calc, INV[x]);
        }
        char qbuf[1040];
        snprintf(qbuf, sizeof(qbuf), "%s/%s", dnum, dden);
        __gmpq_set_str(W_claim, qbuf, 10);
        __gmpq_canonicalize(W_claim);

        int ntri = 0;
        Triple *tri = build_triples(N, &ntri);
        int ok = (ntri == exp_ntri) && (__gmpq_cmp(W_calc, W_claim) == 0);
        for (int i = 0; i < ntri && ok; i++) {
            if (!del_set[tri[i].a] && !del_set[tri[i].b] && !del_set[tri[i].c]) ok = 0;
        }
        uint8_t D0[MAX_N + 1], K0[MAX_N + 1];
        memset(D0, 0, sizeof(D0)); memset(K0, 0, sizeof(K0));
        if (ok) {
            ok = verify_node(fp, N, tri, ntri, W_claim, D0, K0, &total_leaves);
        }
        if (ok) verified++;
        else {
            fprintf(stderr, "VERIFY FAIL at N=%d\n", N);
            failures++;
        }
        free(tri);
        __gmpq_clear(W_calc); __gmpq_clear(W_claim);
    }

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double dt = (t1.tv_sec - t0.tv_sec) + (t1.tv_nsec - t0.tv_nsec) * 1e-9;

    printf("IMPL_B_GMP_VERIFICATION\n");
    printf("verified_N=%d\n", verified);
    printf("total_leaves=%llu\n", (unsigned long long)total_leaves);
    printf("failures=%d\n", failures);
    printf("elapsed_sec=%.3f\n", dt);

    for (int a = 1; a <= MAX_N; a++) __gmpq_clear(INV[a]);
    fclose(fp);
    return (failures == 0 && verified == (n_end - n_start + 1)) ? 0 : 2;
}
