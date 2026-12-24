/* Arbitrary-precision calculator (dynamic digit arrays).
 * Integers are exact. Decimals keep every integer digit and `gprec`
 * fractional digits (default 100, override with --prec N).
 * Exact rationals are the default: + - * / stay reduced fractions.
 * --approx, CALC_APPROX=1, or the `approx` command uses decimal arithmetic.
 * --exact or the `exact` command turns exact mode back on.
 * --decimal, CALC_DECIMAL=1, or `decimal` prints exact results as decimals.
 * `fraction` or --fraction prints n/d = decimal again.
 *
 * C89 translation of calc_full. Same behavior.
 * Unix:   gcc -std=c89 -pedantic -O2 -o calc_c89 calc_c89.c
 * MinGW:  gcc -std=c89 -pedantic -O2 -o calc_c89.exe calc_c89.c
 * MSVC:   cl /O2 /Fe:calc_c89.exe calc_c89.c
 */
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdarg.h>
#include <ctype.h>

static int gprec = 100;
static int use_degrees = 0;
static int use_exact = 1;
static int print_decimal = 0;
static int gerr = 0;
static char gerr_msg[512];
static void errf(const char *fmt, ...) {
    if (gerr) return;
    { va_list ap;
    va_start(ap, fmt);
    vsprintf(gerr_msg, fmt, ap);
    va_end(ap);
    gerr = 1;
} }

typedef struct { char *s; size_t n, cap; } SBuf;
static void sb_init(SBuf *b) { b->s = NULL; b->n = b->cap = 0; }
static void sb_putc(SBuf *b, int c) {
    if (b->n + 2 > b->cap) {
        size_t nc = b->cap ? b->cap * 2 : 64;
        while (nc < b->n + 2) nc *= 2;
        { char *ns = (char *)realloc(b->s, nc);
        if (!ns) { fprintf(stderr, "out of memory\n"); exit(1); }
        b->s = ns; b->cap = nc;
    } }
    b->s[b->n++] = (char)c;
    b->s[b->n] = 0;
}
static void sb_puts(SBuf *b, const char *s) { while (*s) sb_putc(b, *s++); }
static char *sb_take(SBuf *b) {
    if (!b->s) {
        b->s = (char *)malloc(1);
        if (!b->s) { fprintf(stderr, "out of memory\n"); exit(1); }
        b->s[0] = 0;
    }
    { char *s = b->s;
    b->s = NULL; b->n = b->cap = 0;
    return s;
} }
static char *xstrdup(const char *s) {
    size_t n = strlen(s) + 1;
    char *p = (char *)malloc(n);
    if (!p) { fprintf(stderr, "out of memory\n"); exit(1); }
    memcpy(p, s, n);
    return p;
}
#define FACT_MAX 1000000

typedef struct { int *d; int n, cap, sign; } BigInt; /* LSD first */
typedef struct { BigInt m; int scale; } BigDec;      /* value = m * 10^(-scale) */

static void bi_init(BigInt *a) { a->d = NULL; a->n = a->cap = a->sign = 0; }
static void bi_free(BigInt *a) { free(a->d); bi_init(a); }
static void bi_grow(BigInt *a, int n) {
    if (n <= a->cap) return;
    { int nc = a->cap ? a->cap : 16;
    while (nc < n) nc *= 2;
    { int *nd = realloc(a->d, (size_t)nc * sizeof(int));
    if (!nd) { fprintf(stderr, "out of memory\n"); exit(1); }
    a->d = nd; a->cap = nc;
} } }
static void bi_norm(BigInt *a) {
    while (a->n > 1 && a->d[a->n - 1] == 0) a->n--;
    if (a->n == 0 || (a->n == 1 && a->d[0] == 0)) { a->n = a->sign = 0; }
}
static void bi_set(BigInt *a, long v) {
    bi_free(a); bi_init(a);
    if (!v) return;
    a->sign = v < 0 ? -1 : 1;
    if (v < 0) v = -v;
    bi_grow(a, 24);
    while (v) { a->d[a->n++] = (int)(v % 10); v /= 10; }
}
static BigInt bi_clone(const BigInt *s) {
    BigInt r; bi_init(&r);
    if (!s->n) return r;
    bi_grow(&r, s->n);
    memcpy(r.d, s->d, (size_t)s->n * sizeof(int));
    r.n = s->n; r.sign = s->sign;
    return r;
}
static int bi_ucmp(const BigInt *a, const BigInt *b) {
    if (a->n != b->n) return a->n - b->n;
    { int i; for (i = a->n - 1; i >= 0; i--)
        if (a->d[i] != b->d[i]) return a->d[i] - b->d[i];
    }return 0;
}
/* absolute add; does not free inputs */
static BigInt bi_uadd(const BigInt *a, const BigInt *b) {
    BigInt r; bi_init(&r);
    { int n = a->n > b->n ? a->n : b->n, c = 0;
    bi_grow(&r, n + 2);
    { int i; for (i = 0; i < n || c; i++) {
        int s = c + (i < a->n ? a->d[i] : 0) + (i < b->n ? b->d[i] : 0);
        r.d[r.n++] = s % 10; c = s / 10;
    }}
    r.sign = 1; bi_norm(&r);
    return r;
} }
/* |a| >= |b|; absolute sub */
static BigInt bi_usub(const BigInt *a, const BigInt *b) {
    BigInt r; bi_init(&r);
    bi_grow(&r, a->n + 1);
    { int br = 0;
    { int i; for (i = 0; i < a->n; i++) {
        int df = a->d[i] - br - (i < b->n ? b->d[i] : 0);
        if (df < 0) { df += 10; br = 1; } else br = 0;
        r.d[r.n++] = df;
    }}
    r.sign = 1; bi_norm(&r);
    return r;
} }
static BigInt bi_add(const BigInt *a, const BigInt *b) {
    if (!a->sign) return bi_clone(b);
    if (!b->sign) return bi_clone(a);
    if (a->sign == b->sign) {
        BigInt r = bi_uadd(a, b); r.sign = a->sign; return r;
    }
    { int cmp = bi_ucmp(a, b);
    if (cmp == 0) { BigInt z; bi_init(&z); return z; }
    if (cmp > 0) { BigInt r = bi_usub(a, b); r.sign = a->sign; return r; }
    { BigInt r = bi_usub(b, a); r.sign = b->sign; return r;
} } }
static BigInt bi_mul(const BigInt *a, const BigInt *b) {
    BigInt r; bi_init(&r);
    if (!a->sign || !b->sign) return r;
    bi_grow(&r, a->n + b->n + 2);
    { int i; for (i = 0; i < a->n + b->n + 2; i++) r.d[i] = 0;}
    { int i; for (i = 0; i < a->n; i++) {
        int c = 0;
        { int j; for (j = 0; j < b->n || c; j++) {
            long cur = r.d[i + j] + c;
            if (j < b->n) cur += (long)a->d[i] * b->d[j];
            r.d[i + j] = (int)(cur % 10); c = (int)(cur / 10);
        }}
    }}
    r.n = a->n + b->n + 1; r.sign = a->sign * b->sign;
    bi_norm(&r);
    return r;
}
static BigInt bi_mul_small(const BigInt *a, int k) {
    BigInt r; bi_init(&r);
    if (!k || !a->sign) return r;
    { int neg = k < 0; if (neg) k = -k;
    bi_grow(&r, a->n + 12);
    { int c = 0;
    { int i; for (i = 0; i < a->n || c; i++) {
        c += (i < a->n ? a->d[i] : 0) * k;
        r.d[r.n++] = c % 10; c /= 10;
    }}
    r.sign = a->sign * (neg ? -1 : 1); bi_norm(&r);
    return r;
} } }
/* truncating integer division of absolutes; sign = sign(a)*sign(b) */
static BigInt bi_div(const BigInt *a, const BigInt *b) {
    BigInt q; bi_init(&q);
    if (!b->sign) { errf("error: division by zero"); return q; }
    if (!a->sign) return q;
    { BigInt rem; bi_init(&rem);
    bi_grow(&q, a->n + 1);
    { int i; for (i = 0; i < a->n + 1; i++) q.d[i] = 0;}
    q.n = a->n;
    { int i; for (i = a->n - 1; i >= 0; i--) {
        bi_grow(&rem, rem.n + 2);
        { int j; for (j = rem.n; j >= 1; j--) rem.d[j] = rem.d[j - 1];}
        rem.d[0] = a->d[i];
        rem.n = rem.n ? rem.n + 1 : 1;
        rem.sign = rem.n ? 1 : 0;
        bi_norm(&rem);
        { int dig = 0;
        for (dig = 9; dig >= 0; dig--) {
            BigInt prod = bi_mul_small(b, dig);
            int cmp = bi_ucmp(&prod, &rem);
            bi_free(&prod);
            if (cmp <= 0) break;
        }
        q.d[i] = dig;
        if (dig) {
            BigInt prod = bi_mul_small(b, dig);
            BigInt nr = bi_usub(&rem, &prod);
            bi_free(&rem); bi_free(&prod); rem = nr;
        }
    } }}
    q.sign = a->sign * b->sign;
    bi_norm(&q); bi_free(&rem);
    return q;
} }
static BigInt bi_pow_int(const BigInt *base, int exp) {
    BigInt r; bi_init(&r); bi_set(&r, 1);
    if (exp < 0) { bi_free(&r); bi_init(&r); return r; }
    { BigInt b = bi_clone(base);
    int e = exp;
    while (e > 0) {
        if (e & 1) { BigInt t = bi_mul(&r, &b); bi_free(&r); r = t; }
        e >>= 1;
        if (e) { BigInt t = bi_mul(&b, &b); bi_free(&b); b = t; }
    }
    bi_free(&b);
    return r;
} }
/* Factorial via a base-10000 product tree. Schoolbook on decimal digits
   gets too slow well before a million; balanced multiplies do not. */
#define LIMB_BASE 10000u
#define KARAT_CUT 40
typedef struct { unsigned long *d; int n, cap; } Limb;
static void limb_init(Limb *a) { a->d = NULL; a->n = 0; a->cap = 0; }
static void limb_free(Limb *a) { free(a->d); a->d = NULL; a->n = 0; a->cap = 0; }
static void limb_grow(Limb *a, int n) {
    int c;
    unsigned long *nd;
    if (n <= a->cap) return;
    if (n > INT_MAX / 2) {
        c = n;
    } else {
        c = a->cap > 0 ? a->cap : 8;
        while (c < n) c *= 2;
    }
    nd = (unsigned long *)realloc(a->d, (size_t)c * sizeof(unsigned long));
    if (!nd) { fprintf(stderr, "out of memory\n"); exit(1); }
    a->d = nd; a->cap = c;
}
static void limb_norm(Limb *a) {
    while (a->n > 0 && a->d[a->n - 1] == 0) a->n--;
}
static Limb limb_from_u64(unsigned long v) {
    Limb r; limb_init(&r);
    if (!v) return r;
    limb_grow(&r, 3);
    while (v) { r.d[r.n++] = (unsigned long)(v % LIMB_BASE); v /= LIMB_BASE; }
    return r;
}
static Limb limb_add(const Limb *a, const Limb *b) {
    Limb r; limb_init(&r);
    { int n = a->n > b->n ? a->n : b->n;
    limb_grow(&r, n + 1);
    { unsigned long c = 0;
    int i = 0;
    for (; i < n || c; i++) {
        c += (unsigned long)(i < a->n ? a->d[i] : 0) + (i < b->n ? b->d[i] : 0);
        if (i >= r.cap) limb_grow(&r, i + 1);
        r.d[i] = (unsigned long)(c % LIMB_BASE);
        c /= LIMB_BASE;
    }
    r.n = i;
    return r;
} } }
static Limb limb_sub(const Limb *a, const Limb *b) {
    Limb r; limb_init(&r);
    limb_grow(&r, a->n ? a->n : 1);
    { long c = 0;
    { int i; for (i = 0; i < a->n; i++) {
        long cur = (long)a->d[i] - c - (i < b->n ? (long)b->d[i] : 0);
        if (cur < 0) { cur += LIMB_BASE; c = 1; } else c = 0;
        r.d[i] = (unsigned long)cur;
    }}
    r.n = a->n;
    limb_norm(&r);
    return r;
} }
static Limb limb_shl(const Limb *a, int s) {
    Limb r; limb_init(&r);
    if (!a->n || s < 0) return r;
    if (a->n > INT_MAX - s) { fprintf(stderr, "out of memory\n"); exit(1); }
    limb_grow(&r, a->n + s);
    { int i; for (i = 0; i < s && i < r.cap; i++) r.d[i] = 0;}
    { int i; for (i = 0; i < a->n && s + i < r.cap; i++) r.d[s + i] = a->d[i];}
    r.n = a->n + s;
    return r;
}
static Limb limb_slice(const Limb *a, int off, int len) {
    Limb r; limb_init(&r);
    if (off >= a->n || len <= 0) return r;
    if (off + len > a->n) len = a->n - off;
    while (len > 0 && a->d[off + len - 1] == 0) len--;
    if (len <= 0) return r;
    limb_grow(&r, len);
    { int i; for (i = 0; i < len; i++) r.d[i] = a->d[off + i];}
    r.n = len;
    return r;
}
static Limb limb_mul(const Limb *a, const Limb *b);
static Limb limb_mul_school(const Limb *a, const Limb *b) {
    Limb r; limb_init(&r);
    if (!a->n || !b->n) return r;
    { int rn = a->n + b->n;
    limb_grow(&r, rn + 1);
    { int i; for (i = 0; i < rn + 1; i++) r.d[i] = 0;}
    r.n = rn;
    { int i; for (i = 0; i < a->n; i++) {
        unsigned long c = 0;
        { int j; for (j = 0; j < b->n; j++) {
            c += (unsigned long)r.d[i + j] + (unsigned long)a->d[i] * b->d[j];
            r.d[i + j] = (unsigned long)(c % LIMB_BASE);
            c /= LIMB_BASE;
        }}
        { int k = i + b->n;
        while (c) {
            c += r.d[k];
            r.d[k] = (unsigned long)(c % LIMB_BASE);
            c /= LIMB_BASE;
            k++;
        }
    } }}
    limb_norm(&r);
    return r;
} }
static Limb limb_mul(const Limb *a, const Limb *b) {
    if (!a->n || !b->n) { Limb z; limb_init(&z); return z; }
    if (a->n < KARAT_CUT || b->n < KARAT_CUT) return limb_mul_school(a, b);
    { int n = a->n > b->n ? a->n : b->n;
    int m = (n + 1) / 2;
    Limb al = limb_slice(a, 0, m);
    Limb ah = limb_slice(a, m, a->n - m);
    Limb bl = limb_slice(b, 0, m);
    Limb bh = limb_slice(b, m, b->n - m);
    Limb z0 = limb_mul(&al, &bl);
    Limb z2 = limb_mul(&ah, &bh);
    Limb asum = limb_add(&al, &ah);
    Limb bsum = limb_add(&bl, &bh);
    Limb z1m = limb_mul(&asum, &bsum);
    Limb t = limb_sub(&z1m, &z0);
    Limb z1 = limb_sub(&t, &z2);
    Limb z1s = limb_shl(&z1, m);
    Limb z2s = limb_shl(&z2, 2 * m);
    Limb s1 = limb_add(&z0, &z1s);
    Limb r = limb_add(&s1, &z2s);
    limb_free(&al); limb_free(&ah); limb_free(&bl); limb_free(&bh);
    limb_free(&z0); limb_free(&z2); limb_free(&asum); limb_free(&bsum);
    limb_free(&z1m); limb_free(&t); limb_free(&z1); limb_free(&z1s); limb_free(&z2s);
    limb_free(&s1);
    return r;
} }
static Limb prod_range(int lo, int hi) {
    if (lo > hi) return limb_from_u64(1);
    if (hi - lo < 8) {
        unsigned long p = 1;
        Limb acc = limb_from_u64(1);
        { int i; for (i = lo; i <= hi; i++) {
            if (i > 1 && p > ULONG_MAX / (unsigned long)i) {
                Limb f = limb_from_u64(p);
                Limb n = limb_mul(&acc, &f);
                limb_free(&acc); limb_free(&f); acc = n;
                p = 1;
            }
            p *= (unsigned)i;
        }}
        { Limb f = limb_from_u64(p);
        Limb n = limb_mul(&acc, &f);
        limb_free(&acc); limb_free(&f);
        return n;
    } }
    { int mid = lo + (hi - lo) / 2;
    Limb L = prod_range(lo, mid);
    Limb R = prod_range(mid + 1, hi);
    Limb P = limb_mul(&L, &R);
    limb_free(&L); limb_free(&R);
    return P;
} }
static BigInt limb_to_bi(const Limb *a) {
    BigInt r; bi_init(&r);
    if (!a->n) { bi_set(&r, 0); return r; }
    bi_grow(&r, a->n * 4 + 2);
    { int i; for (i = 0; i < a->n; i++) {
        unsigned v = a->d[i];
        { int k; for (k = 0; k < 4; k++) {
            r.d[r.n++] = (int)(v % 10);
            v /= 10;
        }}
    }}
    r.sign = 1;
    bi_norm(&r);
    return r;
}
static BigInt bi_fact(int n) {
    BigInt r; bi_init(&r);
    if (n < 2) { bi_set(&r, 1); return r; }
    { Limb f = prod_range(2, n);
    r = limb_to_bi(&f);
    limb_free(&f);
    return r;
} }
static void bi_print(SBuf *o, const BigInt *a) {
    if (!a->sign) { sb_putc(o, '0'); return; }
    if (a->sign < 0) sb_putc(o, '-');
    { int i; for (i = a->n - 1; i >= 0; i--) sb_putc(o, '0' + a->d[i]);}
}

/* ---------- decimals ---------- */
static void bd_free(BigDec *a) { bi_free(&a->m); a->scale = 0; }
static BigDec bd_from_str(const char *s);
static BigDec bd_from_long(long v) {
    BigDec r; bi_init(&r.m); r.scale = 0; bi_set(&r.m, v); return r;
}
static BigDec bd_from_u64(unsigned long v) {
    char buf[32];
    int i = 0;
    if (!v) buf[i++] = '0';
    else {
        char rev[32];
        int n = 0;
        while (v) { rev[n++] = (char)('0' + (int)(v % 10)); v /= 10; }
        while (n) buf[i++] = rev[--n];
    }
    buf[i] = 0;
    return bd_from_str(buf);
}
static BigDec bd_clone(const BigDec *a) {
    BigDec r; r.m = bi_clone(&a->m); r.scale = a->scale; return r;
}
static void bd_strip(BigDec *a) {
    while (a->scale > 0 && a->m.n > 0 && a->m.d[0] == 0) {
        { int i; for (i = 0; i < a->m.n - 1; i++) a->m.d[i] = a->m.d[i + 1];}
        a->m.n--; a->scale--;
    }
    bi_norm(&a->m);
}
/* keep all integer digits and at most gprec fractional digits */
static void bd_trim(BigDec *a) {
    int frac = a->scale < a->m.n ? a->scale : a->m.n;
    int keep_frac = gprec + 16;
    if (frac > keep_frac) {
        int drop = frac - keep_frac;
        { int i; for (i = 0; i < a->m.n - drop; i++) a->m.d[i] = a->m.d[i + drop];}
        a->m.n -= drop; a->scale -= drop;
        bi_norm(&a->m);
    }
}
static BigDec bd_from_str(const char *s) {
    BigDec r; bi_init(&r.m); r.scale = 0;
    { int i = 0, neg = 0;
    if (s[i] == '+' || s[i] == '-') { neg = s[i] == '-'; i++; }
    bi_grow(&r.m, (int)strlen(s) + 2);
    { int seen = 0, dot = 0;
    for (; s[i]; i++) {
        if (s[i] == '.') { dot = 1; continue; }
        if (!isdigit((unsigned char)s[i])) break;
        r.m.d[r.m.n++] = s[i] - '0';
        if (dot) r.scale++;
        seen = 1;
    }
    if (!seen) return r;
    /* stored MSD first temporarily — reverse to LSD */
    { int a; int b; for (a = 0, b = r.m.n - 1; a < b; a++, b--) {
        int t = r.m.d[a]; r.m.d[a] = r.m.d[b]; r.m.d[b] = t;
    }}
    r.m.sign = neg ? -1 : 1;
    bi_norm(&r.m);
    bd_strip(&r);
    return r;
} } }
static void bd_round_to(BigDec *a, int prec) {
    if (prec < 0) prec = 0;
    if (!a->m.sign || a->scale <= prec) return;
    { int drop = a->scale - prec;
    int round_up = (a->m.d && a->m.n > drop - 1 && a->m.d[drop - 1] >= 5);
    if (drop < a->m.n) {
        { int i; for (i = 0; i < a->m.n - drop; i++) a->m.d[i] = a->m.d[i + drop];}
        a->m.n -= drop;
    } else {
        a->m.n = 0;
        a->m.sign = 0;
    }
    a->scale = prec;
    bi_norm(&a->m);
    if (round_up) {
        BigInt one; bi_init(&one); bi_set(&one, 1);
        if (a->m.sign < 0) one.sign = -1;
        if (!a->m.sign) {
            bi_free(&a->m);
            a->m = one;
            a->scale = prec;
        } else {
            BigInt s = bi_add(&a->m, &one);
            bi_free(&a->m); bi_free(&one);
            a->m = s;
        }
    }
    bd_strip(a);
} }
static void bd_print(SBuf *o, const BigDec *src) {
    BigDec a = bd_clone(src);
    bd_round_to(&a, gprec);
    if (!a.m.sign) { sb_putc(o, '0'); bd_free(&a); return; }
    if (a.m.sign < 0) sb_putc(o, '-');
    { int id = a.m.n - a.scale;
    if (id <= 0) {
        sb_puts(o, "0.");
        { int i; for (i = 0; i < -id; i++) sb_putc(o, '0');}
        { int i; for (i = a.m.n - 1; i >= 0; i--) sb_putc(o, '0' + a.m.d[i]);}
    } else {
        { int i; for (i = a.m.n - 1; i >= a.scale; i--) sb_putc(o, '0' + a.m.d[i]);}
        if (a.scale > 0) {
            sb_putc(o, '.');
            { int i; for (i = a.scale - 1; i >= 0; i--) sb_putc(o, '0' + a.m.d[i]);}
        }
    }
    bd_free(&a);
} }
static void bd_shift(BigInt *a, int ds) { /* * 10^ds */
    if (ds <= 0 || !a->sign) return;
    bi_grow(a, a->n + ds);
    { int i; for (i = a->n - 1; i >= 0; i--) a->d[i + ds] = a->d[i];}
    { int i; for (i = 0; i < ds; i++) a->d[i] = 0;}
    a->n += ds;
}
static BigDec bd_add(BigDec a, BigDec b) {
    BigDec r; bi_init(&r.m);
    { BigInt am = bi_clone(&a.m), bm = bi_clone(&b.m);
    int sa = a.scale, sb = b.scale;
    if (sa < sb) { bd_shift(&am, sb - sa); sa = sb; }
    else if (sb < sa) { bd_shift(&bm, sa - sb); }
    r.m = bi_add(&am, &bm);
    r.scale = sa;
    bi_free(&am); bi_free(&bm);
    bd_trim(&r); bd_strip(&r);
    return r;
} }
static BigDec bd_neg(BigDec a) {
    BigDec r = bd_clone(&a);
    if (r.m.sign) r.m.sign = -r.m.sign;
    return r;
}
static BigDec bd_sub(BigDec a, BigDec b) {
    BigDec nb = bd_neg(b);
    BigDec r = bd_add(a, nb);
    bd_free(&nb);
    return r;
}
static BigDec bd_mul(BigDec a, BigDec b) {
    BigDec r; r.m = bi_mul(&a.m, &b.m); r.scale = a.scale + b.scale;
    bd_trim(&r); bd_strip(&r);
    return r;
}
static BigDec bd_mul_full(BigDec a, BigDec b) {
    BigDec r; r.m = bi_mul(&a.m, &b.m); r.scale = a.scale + b.scale;
    bd_strip(&r);
    return r;
}
static BigDec bd_div_digits(BigDec a, BigDec b, int prec, int trim) {
    BigDec r; bi_init(&r.m); r.scale = 0;
    if (!b.m.sign) { errf("error: division by zero"); return r; }
    if (!a.m.sign) return r;
    if (prec < 1) prec = 1;
    /* Pad enough digits so the integer quotient keeps `prec` fractional digits
       even when the divisor's mantissa is longer than the dividend's. */
    { int shift = prec + b.m.n - a.m.n + 2;
    if (shift < prec) shift = prec;
    { BigInt am = bi_clone(&a.m);
    bd_shift(&am, shift);
    r.m = bi_div(&am, &b.m);
    r.scale = a.scale + shift - b.scale;
    if (r.scale < 0) { bd_shift(&r.m, -r.scale); r.scale = 0; }
    bi_free(&am);
    if (trim) bd_trim(&r);
    bd_strip(&r);
    return r;
} } }
static BigDec bd_div_prec(BigDec a, BigDec b, int prec) { return bd_div_digits(a, b, prec, 1); }
static BigDec bd_div_full(BigDec a, BigDec b, int prec) { return bd_div_digits(a, b, prec, 0); }
static BigDec bd_div(BigDec a, BigDec b) { return bd_div_prec(a, b, gprec + 16); }

static int bd_is_zero(const BigDec *a) { return !a->m.sign; }
static int bd_cmp_abs_int(const BigDec *a, int n) {
    /* compare |a| with small integer n >= 0 */
    BigDec t = bd_from_long(n);
    BigInt am = bi_clone(&a->m), tm = bi_clone(&t.m);
    int sa = a->scale, st = t.scale;
    if (sa < st) bd_shift(&am, st - sa);
    else if (st < sa) bd_shift(&tm, sa - st);
    { int c = bi_ucmp(&am, &tm);
    bi_free(&am); bi_free(&tm); bd_free(&t);
    return c;
} }
static int bd_is_int(const BigDec *a) {
    { int i; for (i = 0; i < a->scale && i < a->m.n; i++) if (a->m.d[i]) return 0;
    }return 1;
}
static int bd_as_small_int(const BigDec *a, int *out) {
    if (!bd_is_int(a)) return 0;
    { long v = 0;
    { int i; for (i = a->m.n - 1; i >= a->scale; i--) {
        v = v * 10 + a->m.d[i];
        if (v > 1000000) return 0;
    }}
    if (!a->m.sign) v = 0;
    else if (a->m.sign < 0) v = -v;
    *out = (int)v;
    return 1;
} }
static int bd_as_bigint(const BigDec *a, BigInt *out) {
    bi_init(out);
    if (!bd_is_int(a)) return 0;
    if (!a->m.sign || a->scale >= a->m.n) return 1;
    bi_grow(out, a->m.n - a->scale);
    { int i; for (i = a->scale; i < a->m.n; i++) out->d[out->n++] = a->m.d[i];}
    out->sign = a->m.sign;
    bi_norm(out);
    return 1;
}

static BigDec bd_pow_int(BigDec base, int exp) {
    if (exp < 0) {
        BigDec p = bd_pow_int(base, -exp);
        BigDec one = bd_from_long(1);
        BigDec r = bd_div(one, p);
        bd_free(&p); bd_free(&one);
        return r;
    }
    { BigDec r = bd_from_long(1);
    BigDec b = bd_clone(&base);
    while (exp > 0) {
        if (exp & 1) { BigDec t = bd_mul(r, b); bd_free(&r); r = t; }
        exp >>= 1;
        if (exp) { BigDec t = bd_mul(b, b); bd_free(&b); b = t; }
    }
    bd_free(&b);
    return r;
} }

/* series */
static BigDec bd_exp(BigDec x);
static BigDec bd_ln(BigDec x);
static BigDec bd_sqrt(BigDec x);
static int bd_cmp_abs_str(const BigDec *a, const char *s);
static int bd_floor_int(const BigDec *a, int *out);

static const char *E =
    "2.718281828459045235360287471352662497757247093699959574966967627724076630353547"
    "59457138217852516642742746639193200305992181741359662904357290033429526059563073"
    "81323286279434907632338298807531952510190115738341879307021540891499348841675092"
    "44761460668082264800168477411853742345442437107539077744992069551702761838606261"
    "33138458300075204493382656029760673711320070932870912744374704723069697720931014"
    "16928368190255151086574637721112523897844250569536967707854499699679468644549059"
    "8793163688923009879313";
static const char *LN2 =
    "0.693147180559945309417232121458176568075500134360255254120680009493393621969694"
    "71560586332699641868754200148102057068573368552023575813055703267075163507596193"
    "07275708283714351903070386238916734711233501153644979552391204751726815749320651"
    "55524734139525882950453007095326366642654104239157814952043740430385500801944170"
    "64167151864471283996817178454695702627163106454615025720740248163777338963855069"
    "52606683411372738737229289564935470257626520988596932019650585547647033067936544"
    "3254763274495125040607";
static const char *LN10 =
    "2.302585092994045684017991454684364207601101488628772976033327900967572609677352"
    "48023599720508959829834196778404228624863340952546508280675666628736909878168948"
    "29072083255546808437998948262331985283935053089653777326288461633662222876982198"
    "86746543667474404243274365155048934314939391479619404400222105101714174800368808"
    "40126470806855677432162283552201148046637156591213734507478569476834636167921018"
    "06445070648000277502684916746550586856935673420670581136429224554405758925724208"
    "2413146956890167589403";
static const char *PI =
    "3.141592653589793238462643383279502884197169399375105820974944592307816406286208"
    "99862803482534211706798214808651328230664709384460955058223172535940812848111745"
    "02841027019385211055596446229489549303819644288109756659334461284756482337867831"
    "65271201909145648566923460348610454326648213393607260249141273724587006606315588"
    "17488152092096282925409171536436789259036001133053054882046652138414695194151160"
    "94330572703657595919530921861173819326117931051185480744623799627495673518857527"
    "2489122793818301194913";

static BigDec bd_exp_series(BigDec x) {
    if (bd_is_zero(&x)) return bd_from_long(1);
    { int neg = x.m.sign < 0;
    BigDec ax = bd_clone(&x);
    if (ax.m.sign < 0) ax.m.sign = 1;
    { int red = 0;
    while (bd_cmp_abs_int(&ax, 1) >= 0 && red < 8) {
        BigDec two = bd_from_long(2);
        BigDec h = bd_div(ax, two);
        bd_free(&ax); bd_free(&two); ax = h;
        red++;
    }
    if (bd_cmp_abs_int(&ax, 1) >= 0) {
        bd_free(&ax);
        errf("error: exp overflow");
        return bd_from_long(0);
    }
    { BigDec sum = bd_from_long(1);
    BigDec term = bd_from_long(1);
    { int n; for (n = 1; n <= gprec + 40; n++) {
        BigDec nt = bd_mul(term, ax);
        BigDec nd = bd_from_long(n);
        BigDec nxt = bd_div(nt, nd);
        bd_free(&term); bd_free(&nt); bd_free(&nd);
        term = nxt;
        if (bd_is_zero(&term)) break;
        { BigDec ns = bd_add(sum, term);
        bd_free(&sum); sum = ns;
    } }}
    bd_free(&term); bd_free(&ax);
    { int i; for (i = 0; i < red; i++) {
        BigDec sq = bd_mul(sum, sum);
        bd_free(&sum); sum = sq;
    }}
    if (neg) {
        BigDec one = bd_from_long(1);
        BigDec inv = bd_div(one, sum);
        bd_free(&one); bd_free(&sum); sum = inv;
    }
    return sum;
} } } }
/* exp(x) = 10^(x/ln(10)) = 10^q * exp({frac}*ln(10)).
   For a positive power the series has to be wider than q, or the shift
   turns the truncated tail into wrong low digits. */
static BigDec bd_exp(BigDec x) {
    if (bd_is_zero(&x)) return bd_from_long(1);
    { int id = x.m.n - x.scale;
    if (id < 0) id = 0;
    if (id > 8) {
        errf("error: exp overflow");
        return bd_from_long(0);
    }
    { int oldp = gprec;
    if (x.m.sign > 0 && id > 0) {
        long ip = 0;
        { int i; for (i = x.m.n - 1; i >= x.scale && i >= 0; i--) ip = ip * 10 + x.m.d[i];}
        { long qest = ip / 2 + 2;
        if (qest > 1000000 || (long)oldp + qest > 5000) {
            errf("error: exp overflow");
            return bd_from_long(0);
        }
        gprec = oldp + (int)qest;
    } }
    { BigDec ln10 = bd_from_str(LN10);
    BigDec y = bd_div_prec(x, ln10, gprec + 8);
    int q = 0;
    if (!bd_floor_int(&y, &q)) {
        gprec = oldp;
        bd_free(&ln10); bd_free(&y);
        errf("error: exp overflow");
        return bd_from_long(0);
    }
    { BigDec qdec = bd_from_long(q);
    BigDec r = bd_sub(y, qdec);
    bd_free(&y); bd_free(&qdec);
    if (r.m.sign < 0) { bd_free(&r); r = bd_from_long(0); }
    { BigDec z = bd_mul(r, ln10);
    bd_free(&r); bd_free(&ln10);
    { BigDec ez = bd_exp_series(z);
    bd_free(&z);
    gprec = oldp;
    if (gerr) { bd_free(&ez); return bd_from_long(0); }
    if (q > 0) bd_shift(&ez.m, q);
    else if (q < 0) ez.scale += -q;
    bd_round_to(&ez, oldp + 16);
    return ez;
} } } } } } }

static BigDec bd_ln(BigDec x) {
    if (x.m.sign <= 0) { errf("error: ln of non-positive"); return bd_from_long(0); }
    { BigDec work = bd_clone(&x);
    /* work = mantissa in [1, 10), p = floor(log10(x)). One shift, any size. */
    long p = (long)work.m.n - 1L - (long)work.scale;
    work.scale = work.m.n - 1;
    { BigDec acc = bd_from_long(0);
    if (p) {
        BigDec ln10 = bd_from_str(LN10);
        BigDec pe = bd_from_long(p);
        BigDec prod = bd_mul(ln10, pe);
        bd_free(&acc); acc = prod;
        bd_free(&ln10); bd_free(&pe);
    }
    /* Pull the argument near 1 so the Taylor series converges in about gprec terms. */
    { int sq = 0;
    while (sq < 40) {
        int hi = bd_cmp_abs_str(&work, "1.01") > 0;
        int lo = bd_cmp_abs_str(&work, "0.99") < 0;
        if (!hi && !lo) break;
        { BigDec r = bd_sqrt(work);
        bd_free(&work); work = r;
        sq++;
    } }
    /* series ln(1+z), z = work-1 */
    { BigDec one = bd_from_long(1);
    BigDec z = bd_sub(work, one);
    bd_free(&work); bd_free(&one);
    { BigDec sum = bd_from_long(0);
    BigDec term = bd_clone(&z);
    int sgn = 1;
    { int n; for (n = 1; n <= gprec + 20; n++) {
        BigDec nd = bd_from_long(n);
        BigDec piece = bd_div(term, nd);
        bd_free(&nd);
        if (sgn < 0) { BigDec np = bd_neg(piece); bd_free(&piece); piece = np; }
        { BigDec ns = bd_add(sum, piece);
        bd_free(&piece); bd_free(&sum); sum = ns;
        { BigDec nxt = bd_mul(term, z);
        bd_free(&term); term = nxt;
        sgn = -sgn;
        if (bd_is_zero(&term)) break;
    } } }}
    bd_free(&term); bd_free(&z);
    { int i; for (i = 0; i < sq; i++) {
        BigDec two = bd_from_long(2);
        BigDec ns = bd_mul(sum, two);
        bd_free(&two); bd_free(&sum); sum = ns;
    }}
    { BigDec r = bd_add(acc, sum);
    bd_free(&acc); bd_free(&sum);
    return r;
} } } } } } }

static int bd_cmp_abs(const BigDec *a, const BigDec *b) {
    BigInt am = bi_clone(&a->m), bm = bi_clone(&b->m);
    int sa = a->scale, sb = b->scale;
    if (sa < sb) bd_shift(&am, sb - sa);
    else if (sb < sa) bd_shift(&bm, sa - sb);
    { int c = bi_ucmp(&am, &bm);
    bi_free(&am); bi_free(&bm);
    return c;
} }
/* integer part of a nonnegative value */
static BigDec bd_trunc_abs(const BigDec *a) {
    BigDec r; bi_init(&r.m); r.scale = 0;
    { int id = a->m.n - a->scale;
    if (!a->m.sign || id <= 0) return r;
    bi_grow(&r.m, id);
    { int i; for (i = 0; i < id; i++) r.m.d[i] = a->m.d[i + a->scale];}
    r.m.n = id; r.m.sign = 1;
    bi_norm(&r.m);
    return r;
} }
/* floor(a) if it fits in a signed 32-bit int. */
static int bd_floor_int(const BigDec *a, int *out) {
    if (!a->m.sign) { *out = 0; return 1; }
    { BigDec t = bd_trunc_abs(a);
    int whole = bd_is_int(a);
    int mag = 0, ok = 1;
    if (t.m.sign) ok = bd_as_small_int(&t, &mag);
    bd_free(&t);
    if (!ok) return 0;
    if (a->m.sign < 0) {
        if (!whole) {
            if (mag >= 1000000) return 0;
            *out = -(mag + 1);
        } else *out = -mag;
    } else *out = mag;
    return 1;
} }
/* |a| < 10^-(prec+8): smaller than a rounding error, not a real angle. */
static int bd_abs_tiny(const BigDec *a) {
    int id;
    if (!a->m.sign) return 1;
    id = a->m.n - a->scale;
    return id < -(gprec + 8);
}
/* Reduce |x| into [0, pi/4]. swap means sin and cos trade places. */
static BigDec bd_reduce_trig(BigDec x, int *sin_neg, int *cos_neg, int *swap) {
    *sin_neg = x.m.sign < 0;
    *cos_neg = 0;
    *swap = 0;
    { BigDec ax = bd_clone(&x);
    if (ax.m.sign < 0) ax.m.sign = 1;
    { BigDec pi = bd_from_str(PI);
    BigDec two = bd_from_long(2);
    BigDec twopi = bd_mul_full(two, pi);
    BigDec half = bd_div(pi, two);
    int id = ax.m.n - ax.scale;
    if (id < 0) id = 0;
    if (id + gprec + 24 > pi.scale || id > 4000) {
        errf("error: trig argument too large");
        bd_free(&ax); bd_free(&pi); bd_free(&two); bd_free(&twopi); bd_free(&half);
        return bd_from_long(0);
    }
    if (bd_cmp_abs(&ax, &twopi) >= 0) {
        int prec = id + gprec + 32;
        if (prec < gprec + 32) prec = gprec + 32;
        { BigDec q = bd_div_full(ax, twopi, prec);
        BigDec n = bd_trunc_abs(&q);
        bd_free(&q);
        if (n.m.sign) {
            BigDec prod = bd_mul_full(n, twopi);
            BigDec rem = bd_sub(ax, prod);
            bd_free(&prod); bd_free(&ax); ax = rem;
        }
        bd_free(&n);
    } }
    { int i; for (i = 0; i < 4 && ax.m.sign < 0; i++) {
        BigDec s = bd_add(ax, twopi);
        bd_free(&ax); ax = s;
    }}
    { int i; for (i = 0; i < 4 && ax.m.sign > 0 && bd_cmp_abs(&ax, &twopi) >= 0; i++) {
        BigDec d = bd_sub(ax, twopi);
        bd_free(&ax); ax = d;
    }}
    if (ax.m.sign > 0 && bd_cmp_abs(&ax, &pi) > 0) {
        BigDec d = bd_sub(twopi, ax);
        bd_free(&ax); ax = d;
        *sin_neg = !*sin_neg;
    }
    if (ax.m.sign > 0 && bd_cmp_abs(&ax, &half) > 0) {
        BigDec d = bd_sub(pi, ax);
        bd_free(&ax); ax = d;
        *cos_neg = !*cos_neg;
    }
    if (ax.m.sign > 0) {
        BigDec diff = bd_sub(ax, half);
        if (bd_abs_tiny(&diff)) {
            bd_free(&ax);
            ax = bd_from_long(0);
            *swap = 1;
        }
        bd_free(&diff);
    }
    if (!*swap && ax.m.sign > 0) {
        BigDec quarter = bd_div(half, two);
        if (bd_cmp_abs(&ax, &quarter) >= 0) {
            BigDec d = bd_sub(half, ax);
            bd_free(&ax); ax = d;
            *swap = 1;
        }
        bd_free(&quarter);
    }
    bd_free(&pi); bd_free(&two); bd_free(&twopi); bd_free(&half);
    if (ax.m.sign < 0) { bd_free(&ax); return bd_from_long(0); }
    return ax;
} } }
static BigDec bd_sin_raw(BigDec xr) {
    BigDec sum = bd_from_long(0);
    BigDec x2 = bd_mul(xr, xr);
    BigDec term = bd_clone(&xr);
    int sgn = 1;
    int maxk = gprec + 80;
    int k;
    if (maxk < 40) maxk = 40;
    for (k = 0; k < maxk; k++) {
        BigDec piece = bd_clone(&term);
        if (sgn < 0) { BigDec np = bd_neg(piece); bd_free(&piece); piece = np; }
        { BigDec ns = bd_add(sum, piece);
        unsigned long fa = 2ul * (unsigned)k + 2;
        unsigned long fb = 2ul * (unsigned)k + 3;
        BigDec t1, d1, t2, d2, t3;
        bd_free(&piece); bd_free(&sum); sum = ns;
        t1 = bd_mul(term, x2);
        d1 = bd_from_u64(fa);
        t2 = bd_div(t1, d1);
        d2 = bd_from_u64(fb);
        t3 = bd_div(t2, d2);
        bd_free(&term); bd_free(&t1); bd_free(&d1); bd_free(&t2); bd_free(&d2);
        term = t3;
        sgn = -sgn;
        if (bd_is_zero(&term)) break;
        }
    }
    bd_free(&term); bd_free(&x2); bd_free(&xr);
    return sum;
}
static BigDec bd_cos_raw(BigDec xr) {
    BigDec sum = bd_from_long(1);
    BigDec x2 = bd_mul(xr, xr);
    BigDec term = bd_from_long(1);
    int sgn = -1;
    int maxk = gprec + 80;
    int k;
    if (maxk < 40) maxk = 40;
    for (k = 0; k < maxk; k++) {
        unsigned long fa = 2ul * (unsigned)k + 1;
        unsigned long fb = 2ul * (unsigned)k + 2;
        BigDec t1 = bd_mul(term, x2);
        BigDec d1 = bd_from_u64(fa);
        BigDec t2 = bd_div(t1, d1);
        BigDec d2 = bd_from_u64(fb);
        BigDec t3 = bd_div(t2, d2);
        bd_free(&term); bd_free(&t1); bd_free(&d1); bd_free(&t2); bd_free(&d2);
        term = t3;
        if (bd_is_zero(&term)) break;
        { BigDec piece = bd_clone(&term);
        if (sgn < 0) { BigDec np = bd_neg(piece); bd_free(&piece); piece = np; }
        { BigDec ns = bd_add(sum, piece);
        bd_free(&piece); bd_free(&sum); sum = ns;
        sgn = -sgn;
        } }
    }
    bd_free(&term); bd_free(&x2); bd_free(&xr);
    return sum;
}
static BigDec bd_sin(BigDec x) {
    int sn = 0, cn = 0, sw = 0;
    BigDec xr = bd_reduce_trig(x, &sn, &cn, &sw);
    BigDec sum = sw ? bd_cos_raw(xr) : bd_sin_raw(xr);
    (void)cn;
    if (sn && sum.m.sign) sum.m.sign = -sum.m.sign;
    return sum;
}
static BigDec bd_cos(BigDec x) {
    int sn = 0, cn = 0, sw = 0;
    BigDec xr = bd_reduce_trig(x, &sn, &cn, &sw);
    BigDec sum = sw ? bd_sin_raw(xr) : bd_cos_raw(xr);
    (void)sn;
    if (cn && sum.m.sign) sum.m.sign = -sum.m.sign;
    return sum;
}
static BigDec bd_tan(BigDec x) {
    BigDec s = bd_sin(x), c = bd_cos(x);
    BigDec r;
    if (bd_is_zero(&c)) {
        errf("error: tan undefined");
        bd_free(&s); bd_free(&c);
        return bd_from_long(0);
    }
    r = bd_div(s, c);
    bd_free(&s); bd_free(&c);
    return r;
}
static BigDec bd_pow10_small(int exp) {
    BigDec r; bi_init(&r.m); bi_set(&r.m, 1); r.scale = 0;
    if (exp > 0) bd_shift(&r.m, exp);
    else if (exp < 0) r.scale = -exp;
    return r;
}
static int bd_same(const BigDec *a, const BigDec *b) {
    if (a->scale != b->scale || a->m.sign != b->m.sign || a->m.n != b->m.n) return 0;
    { int i; for (i = 0; i < a->m.n; i++) if (a->m.d[i] != b->m.d[i]) return 0;
    }return 1;
}
static BigDec bd_sqrt(BigDec x) {
    if (x.m.sign < 0) { errf("error: sqrt of negative"); return bd_from_long(0); }
    if (bd_is_zero(&x)) return bd_from_long(0);
    { int id = x.m.n - x.scale;
    BigDec g = bd_pow10_small((id - 1) / 2);
    BigDec two = bd_from_long(2);
    { int i; for (i = 0; i < 64; i++) {
        BigDec q = bd_div(x, g);
        BigDec s = bd_add(g, q);
        BigDec n = bd_div(s, two);
        bd_free(&q); bd_free(&s);
        { int same = bd_same(&n, &g);
        bd_free(&g); g = n;
        if (same) break;
    } }}
    bd_free(&two);
    return g;
} }
static void bd_add_square(BigDec *sum, BigDec x) {
    BigDec sq = bd_mul(x, x);
    BigDec ns = bd_add(*sum, sq);
    bd_free(&sq);
    bd_free(sum);
    *sum = ns;
}
static BigDec bd_abs(BigDec x);
static BigInt bi_iroot(const BigInt *a, int n, int *exact);
static int bd_as_ratio(const BigDec *src, long *num, long *den) {
    int ei, i, sgn;
    BigDec x;
    long n2, n1, d2, d1;
    if (bd_as_small_int(src, &ei)) { *num = ei; *den = 1; return 1; }
    sgn = src->m.sign < 0 ? -1 : 1;
    x = bd_abs(*src);
    n2 = 0; n1 = 1; d2 = 1; d1 = 0;
    for (i = 0; i < 48; i++) {
        int ai;
        long n, d;
        BigDec ip, fr, one, nx;
        if (bd_is_zero(&x)) break;
        if (!bd_floor_int(&x, &ai) || ai < 0 || ai > 1000000) break;
        if (n1 > 0 && (long)ai > (1000000L - n2) / n1) break;
        if (d1 > 0 && (long)ai > (1000000L - d2) / d1) break;
        n = (long)ai * n1 + n2;
        d = (long)ai * d1 + d2;
        if (d <= 0 || d > 100000L) break;
        n2 = n1; n1 = n; d2 = d1; d1 = d;
        { BigDec ad = bd_from_long(d);
        BigDec xv = bd_abs(*src);
        BigDec pr = bd_mul(xv, ad);
        BigDec nn = bd_from_long(n < 0 ? -n : n);
        BigDec df = bd_sub(pr, nn);
        int good = bd_abs_tiny(&df);
        bd_free(&ad); bd_free(&xv); bd_free(&pr); bd_free(&nn); bd_free(&df);
        if (good && d > 0) {
            *num = sgn < 0 ? -n : n;
            *den = d;
            bd_free(&x);
            return 1;
        } }
        ip = bd_from_long(ai);
        fr = bd_sub(x, ip);
        bd_free(&ip);
        if (bd_is_zero(&fr) || bd_abs_tiny(&fr)) { bd_free(&fr); break; }
        one = bd_from_long(1);
        nx = bd_div(one, fr);
        bd_free(&one); bd_free(&fr); bd_free(&x);
        x = nx;
    }
    bd_free(&x);
    return 0;
}
static BigDec bd_pow(BigDec base, BigDec exp) {
    int ei;
    long pn, pd;
    if (bd_as_small_int(&exp, &ei)) return bd_pow_int(base, ei);
    if (bd_as_ratio(&exp, &pn, &pd) && pd > 0) {
        int negbase = base.m.sign < 0;
        int odd = (pn < 0 ? -pn : pn) % 2;
        BigDec ax, r;
        int got = 0;
        if (negbase && (pd % 2) == 0) {
            errf("error: negative base with non-integer exponent");
            return bd_from_long(0);
        }
        ax = bd_abs(base);
        if (pd > 1 && pd <= 10000 && pn <= 10000 && pn >= -10000) {
            BigInt mag;
            if (bd_as_bigint(&ax, &mag)) {
                int ap = pn < 0 ? (int)-pn : (int)pn;
                if (!mag.sign) {
                    bi_free(&mag);
                    if (pn > 0) r = bd_from_long(0);
                    else if (pn < 0) {
                        errf("error: division by zero");
                        r = bd_from_long(0);
                    } else r = bd_from_long(1);
                    got = 1;
                } else {
                    int exact = 0;
                    BigInt pw = bi_pow_int(&mag, ap);
                    BigInt rt = bi_iroot(&pw, (int)pd, &exact);
                    bi_free(&mag); bi_free(&pw);
                    if (exact) {
                        if (pn < 0) {
                            BigDec one = bd_from_long(1);
                            BigDec den;
                            den.m = rt; den.scale = 0;
                            r = bd_div(one, den);
                            bd_free(&one); bd_free(&den);
                        } else {
                            r.m = rt; r.scale = 0;
                        }
                        got = 1;
                    } else bi_free(&rt);
                }
            }
        }
        if (!got) {
            if (bd_is_zero(&ax)) r = bd_from_long(0);
            else {
                BigDec l = bd_ln(ax);
                BigDec p = bd_mul(l, exp);
                r = bd_exp(p);
                bd_free(&l); bd_free(&p);
            }
        }
        bd_free(&ax);
        if (negbase && odd && r.m.sign) r.m.sign = -1;
        return r;
    }
    if (base.m.sign < 0) {
        errf("error: negative base with non-integer exponent");
        return bd_from_long(0);
    }
    if (bd_is_zero(&base)) return bd_from_long(0);
    { BigDec l = bd_ln(base);
    BigDec p = bd_mul(l, exp);
    BigDec r = bd_exp(p);
    bd_free(&l); bd_free(&p);
    return r;
} }

static BigDec bd_log10(BigDec x) {
    if (x.m.sign <= 0) { errf("error: log10 of non-positive"); return bd_from_long(0); }
    { BigDec l = bd_ln(x), b = bd_from_str(LN10), r = bd_div(l, b);
    bd_free(&l); bd_free(&b);
    return r;
} }
static BigDec bd_log2(BigDec x) {
    if (x.m.sign <= 0) { errf("error: log2 of non-positive"); return bd_from_long(0); }
    { BigDec l = bd_ln(x), b = bd_from_str(LN2), r = bd_div(l, b);
    bd_free(&l); bd_free(&b);
    return r;
} }
static BigDec bd_cbrt(BigDec x) {
    if (bd_is_zero(&x)) return bd_from_long(0);
    { int neg = x.m.sign < 0;
    BigDec ax = bd_clone(&x); if (ax.m.sign < 0) ax.m.sign = 1;
    { int id = ax.m.n - ax.scale;
    BigDec g = bd_pow10_small((id - 1) / 3);
    BigDec two = bd_from_long(2), three = bd_from_long(3);
    { int i; for (i = 0; i < 64; i++) {
        BigDec g2 = bd_mul(g, g);
        BigDec q = bd_div(ax, g2);
        BigDec t = bd_mul(two, g);
        BigDec s = bd_add(t, q);
        BigDec n = bd_div(s, three);
        bd_free(&g2); bd_free(&q); bd_free(&t); bd_free(&s);
        { int same = bd_same(&n, &g);
        bd_free(&g); g = n;
        if (same) break;
    } }}
    bd_free(&ax); bd_free(&two); bd_free(&three);
    if (neg && g.m.sign) g.m.sign = -g.m.sign;
    return g;
} } }
static int bd_cmp_abs_str(const BigDec *a, const char *s) {
    BigDec t = bd_from_str(s);
    BigInt am = bi_clone(&a->m), bm = bi_clone(&t.m);
    int sa = a->scale, sb = t.scale;
    if (sa < sb) bd_shift(&am, sb - sa);
    else if (sb < sa) bd_shift(&bm, sa - sb);
    { int c = bi_ucmp(&am, &bm);
    bi_free(&am); bi_free(&bm); bd_free(&t);
    return c;
} }
static BigDec bd_atan(BigDec x) {
    if (bd_is_zero(&x)) return bd_from_long(0);
    { int neg = x.m.sign < 0;
    BigDec ax = bd_clone(&x);
    if (ax.m.sign < 0) ax.m.sign = 1;
    { int recip = 0;
    if (bd_cmp_abs_int(&ax, 1) > 0) {
        BigDec one = bd_from_long(1), inv = bd_div(one, ax);
        bd_free(&one); bd_free(&ax); ax = inv;
        recip = 1;
    }
    { int reds = 0;
    while (bd_cmp_abs_str(&ax, "0.1") > 0 && reds < 20) {
        BigDec one = bd_from_long(1);
        BigDec x2 = bd_mul(ax, ax);
        BigDec s = bd_add(one, x2);
        BigDec rt = bd_sqrt(s);
        BigDec den = bd_add(one, rt);
        BigDec h = bd_div(ax, den);
        bd_free(&one); bd_free(&x2); bd_free(&s); bd_free(&rt); bd_free(&den); bd_free(&ax);
        ax = h; reds++;
    }
    { BigDec sum = bd_from_long(0);
    BigDec x2 = bd_mul(ax, ax);
    BigDec term = bd_clone(&ax);
    int sgn = 1;
    int nterms = gprec + 80;
    { int n; for (n = 0; n < nterms; n++) {
        BigDec d = bd_from_u64(2ul * (unsigned)n + 1);
        BigDec piece = bd_div(term, d);
        bd_free(&d);
        if (sgn < 0) { BigDec np = bd_neg(piece); bd_free(&piece); piece = np; }
        { BigDec ns = bd_add(sum, piece);
        bd_free(&piece); bd_free(&sum); sum = ns;
        { BigDec nxt = bd_mul(term, x2);
        bd_free(&term); term = nxt;
        sgn = -sgn;
        if (bd_is_zero(&term)) break;
    } } }}
    bd_free(&term); bd_free(&x2); bd_free(&ax);
    { int i; for (i = 0; i < reds; i++) {
        BigDec two = bd_from_long(2), n = bd_mul(sum, two);
        bd_free(&two); bd_free(&sum); sum = n;
    }}
    if (recip) {
        BigDec pi = bd_from_str(PI), two = bd_from_long(2);
        BigDec half = bd_div(pi, two);
        BigDec n = bd_sub(half, sum);
        bd_free(&pi); bd_free(&two); bd_free(&half); bd_free(&sum); sum = n;
    }
    if (neg && sum.m.sign) sum.m.sign = -sum.m.sign;
    return sum;
} } } } }
static BigDec bd_asin(BigDec x) {
    if (bd_cmp_abs_int(&x, 1) > 0) { errf("error: asin domain"); return bd_from_long(0); }
    if (bd_cmp_abs_int(&x, 1) == 0) {
        BigDec pi = bd_from_str(PI), two = bd_from_long(2);
        BigDec h = bd_div(pi, two);
        bd_free(&pi); bd_free(&two);
        if (x.m.sign < 0 && h.m.sign) h.m.sign = -h.m.sign;
        return h;
    }
    { BigDec half = bd_from_str("0.5");
    int small = bd_cmp_abs(&x, &half) <= 0;
    bd_free(&half);
    if (small) {
        BigDec sum = bd_clone(&x);
        BigDec x2 = bd_mul(x, x);
        BigDec term = bd_clone(&x);
        int maxn = gprec + 80;
        if (maxn < 40) maxn = 40;
        { int n; for (n = 0; n < maxn; n++) {
            unsigned long fa = 2ul * (unsigned)n + 1;
            unsigned long fb = 2ul * (unsigned)n + 2;
            unsigned long fc = 2ul * (unsigned)n + 3;
            BigDec t1 = bd_mul(term, x2);
            BigDec n1 = bd_from_u64(fa);
            BigDec t2 = bd_mul(t1, n1);
            BigDec t2b = bd_mul(t2, n1);
            BigDec d1 = bd_from_u64(fb);
            BigDec t3 = bd_div(t2b, d1);
            BigDec d2 = bd_from_u64(fc);
            BigDec nxt = bd_div(t3, d2);
            bd_free(&t1); bd_free(&n1); bd_free(&t2); bd_free(&t2b);
            bd_free(&d1); bd_free(&t3); bd_free(&d2); bd_free(&term);
            term = nxt;
            if (bd_is_zero(&term)) break;
            { BigDec ns = bd_add(sum, term);
            bd_free(&sum); sum = ns;
        } }}
        bd_free(&x2); bd_free(&term);
        return sum;
    }
    { BigDec one = bd_from_long(1);
    BigDec x2 = bd_mul(x, x);
    BigDec d = bd_sub(one, x2);
    BigDec rt = bd_sqrt(d);
    BigDec q = bd_div(x, rt);
    BigDec r = bd_atan(q);
    bd_free(&one); bd_free(&x2); bd_free(&d); bd_free(&rt); bd_free(&q);
    return r;
} } }
static BigDec bd_acos(BigDec x) {
    BigDec a, pi, two, h, r;
    if (bd_cmp_abs_int(&x, 1) > 0) { errf("error: acos domain"); return bd_from_long(0); }
    a = bd_asin(x);
    pi = bd_from_str(PI); two = bd_from_long(2);
    h = bd_div(pi, two);
    r = bd_sub(h, a);
    bd_free(&a); bd_free(&pi); bd_free(&two); bd_free(&h);
    return r;
}
static BigDec bd_atan2(BigDec y, BigDec x) {
    if (!x.m.sign && !y.m.sign) { errf("error: atan2(0,0)"); return bd_from_long(0); }
    if (!x.m.sign) {
        BigDec pi = bd_from_str(PI), two = bd_from_long(2);
        BigDec h = bd_div(pi, two);
        bd_free(&pi); bd_free(&two);
        if (y.m.sign < 0 && h.m.sign) h.m.sign = -h.m.sign;
        return h;
    }
    { BigDec q = bd_div(y, x);
    BigDec a = bd_atan(q);
    bd_free(&q);
    if (x.m.sign < 0) {
        BigDec pi = bd_from_str(PI);
        if (y.m.sign < 0 && pi.m.sign) pi.m.sign = -pi.m.sign;
        { BigDec s = bd_add(a, pi);
        bd_free(&a); bd_free(&pi); a = s;
    } }
    return a;
} }
static BigDec bd_sinh(BigDec x) {
    if (bd_cmp_abs_int(&x, 1) <= 0) {
        BigDec sum = bd_clone(&x);
        BigDec x2 = bd_mul(x, x);
        BigDec term = bd_clone(&x);
        int maxn = gprec + 80;
        if (maxn < 40) maxn = 40;
        { int n; for (n = 1; n <= maxn; n++) {
            unsigned long fa = 2ul * (unsigned)n;
            unsigned long fb = 2ul * (unsigned)n + 1;
            BigDec t1 = bd_mul(term, x2);
            BigDec d1 = bd_from_u64(fa);
            BigDec t2 = bd_div(t1, d1);
            BigDec d2 = bd_from_u64(fb);
            BigDec nxt = bd_div(t2, d2);
            bd_free(&term); bd_free(&t1); bd_free(&d1); bd_free(&t2); bd_free(&d2);
            term = nxt;
            if (bd_is_zero(&term)) break;
            { BigDec ns = bd_add(sum, term);
            bd_free(&sum); sum = ns;
        } }}
        bd_free(&x2); bd_free(&term);
        return sum;
    }
    { BigDec ex = bd_exp(x);
    BigDec nx = bd_neg(x);
    BigDec em = bd_exp(nx);
    BigDec d = bd_sub(ex, em);
    BigDec two = bd_from_long(2);
    BigDec r = bd_div(d, two);
    bd_free(&ex); bd_free(&nx); bd_free(&em); bd_free(&d); bd_free(&two);
    return r;
} }
static BigDec bd_cosh(BigDec x) {
    if (bd_cmp_abs_int(&x, 1) <= 0) {
        BigDec sum = bd_from_long(1);
        BigDec x2 = bd_mul(x, x);
        BigDec term = bd_from_long(1);
        int maxn = gprec + 80;
        if (maxn < 40) maxn = 40;
        { int n; for (n = 1; n <= maxn; n++) {
            unsigned long fa = 2ul * (unsigned)n - 1;
            unsigned long fb = 2ul * (unsigned)n;
            BigDec t1 = bd_mul(term, x2);
            BigDec d1 = bd_from_u64(fa);
            BigDec t2 = bd_div(t1, d1);
            BigDec d2 = bd_from_u64(fb);
            BigDec nxt = bd_div(t2, d2);
            bd_free(&term); bd_free(&t1); bd_free(&d1); bd_free(&t2); bd_free(&d2);
            term = nxt;
            if (bd_is_zero(&term)) break;
            { BigDec ns = bd_add(sum, term);
            bd_free(&sum); sum = ns;
        } }}
        bd_free(&x2); bd_free(&term);
        return sum;
    }
    { BigDec ex = bd_exp(x);
    BigDec nx = bd_neg(x);
    BigDec em = bd_exp(nx);
    BigDec s = bd_add(ex, em);
    BigDec two = bd_from_long(2);
    BigDec r = bd_div(s, two);
    bd_free(&ex); bd_free(&nx); bd_free(&em); bd_free(&s); bd_free(&two);
    return r;
} }
/* tanh(x) = sinh/cosh for |x|<=1. For larger |x|,
   tanh(x) = sign * (1 - e^{-2|x|}) / (1 + e^{-2|x|}).
   When e^{-2|x|} is smaller than 10^{-(prec+40)}, the result is +/-1. */
static BigDec bd_tanh(BigDec x) {
    int neg;
    BigDec r;
    if (bd_is_zero(&x)) return bd_from_long(0);
    if (bd_cmp_abs_int(&x, 1) <= 0) {
        BigDec s;
        BigDec c;
        s = bd_sinh(x);
        c = bd_cosh(x);
        r = bd_div(s, c);
        bd_free(&s); bd_free(&c);
        return r;
    }
    neg = x.m.sign < 0;
    {
        BigDec ax;
        BigDec two;
        BigDec twoax;
        BigDec limn;
        BigDec ln10;
        BigDec lim;
        BigDec e;
        ax = bd_clone(&x);
        if (ax.m.sign < 0) ax.m.sign = 1;
        two = bd_from_long(2);
        twoax = bd_mul(two, ax);
        limn = bd_from_long((long)gprec + 40L);
        ln10 = bd_from_str(LN10);
        lim = bd_mul(limn, ln10);
        if (bd_cmp_abs(&twoax, &lim) >= 0) {
            bd_free(&ax); bd_free(&two); bd_free(&twoax);
            bd_free(&limn); bd_free(&ln10); bd_free(&lim);
            r = bd_from_long(1);
            if (neg) r.m.sign = -1;
            return r;
        }
        twoax.m.sign = -1;
        e = bd_exp(twoax);
        bd_free(&ax); bd_free(&two); bd_free(&twoax);
        bd_free(&limn); bd_free(&ln10); bd_free(&lim);
        if (gerr || bd_is_zero(&e)) {
            bd_free(&e);
            r = bd_from_long(gerr ? 0 : 1);
            if (!gerr && neg) r.m.sign = -1;
            return r;
        }
        {
            BigDec one;
            BigDec num;
            BigDec den;
            one = bd_from_long(1);
            num = bd_sub(one, e);
            den = bd_add(one, e);
            r = bd_div(num, den);
            bd_free(&e); bd_free(&one); bd_free(&num); bd_free(&den);
        }
        if (neg && r.m.sign > 0) r.m.sign = -1;
        return r;
    }
}
static BigDec bd_asinh(BigDec x) {
    BigDec x2 = bd_mul(x, x);
    BigDec one = bd_from_long(1);
    BigDec s = bd_add(x2, one);
    BigDec rt = bd_sqrt(s);
    BigDec u = bd_add(x, rt);
    BigDec r = bd_ln(u);
    bd_free(&x2); bd_free(&one); bd_free(&s); bd_free(&rt); bd_free(&u);
    return r;
}
static BigDec bd_acosh(BigDec x) {
    if (bd_cmp_abs_int(&x, 1) < 0 || x.m.sign < 0) {
        errf("error: acosh domain"); return bd_from_long(0);
    }
    { BigDec x2 = bd_mul(x, x);
    BigDec one = bd_from_long(1);
    BigDec d = bd_sub(x2, one);
    BigDec rt = bd_sqrt(d);
    BigDec u = bd_add(x, rt);
    BigDec r = bd_ln(u);
    bd_free(&x2); bd_free(&one); bd_free(&d); bd_free(&rt); bd_free(&u);
    return r;
} }
static BigDec bd_atanh(BigDec x) {
    if (bd_cmp_abs_int(&x, 1) >= 0) { errf("error: atanh domain"); return bd_from_long(0); }
    { BigDec half = bd_from_str("0.5");
    int small = bd_cmp_abs(&x, &half) <= 0;
    bd_free(&half);
    if (small) {
        BigDec sum = bd_clone(&x);
        BigDec x2 = bd_mul(x, x);
        BigDec term = bd_clone(&x);
        int maxn = gprec + 80;
        if (maxn < 40) maxn = 40;
        { int n; for (n = 1; n <= maxn; n++) {
            BigDec nxt = bd_mul(term, x2);
            bd_free(&term); term = nxt;
            if (bd_is_zero(&term)) break;
            { BigDec de = bd_from_u64(2ul * (unsigned)n + 1);
            BigDec piece = bd_div(term, de);
            bd_free(&de);
            { BigDec ns = bd_add(sum, piece);
            bd_free(&piece); bd_free(&sum); sum = ns;
        } } }}
        bd_free(&x2); bd_free(&term);
        return sum;
    }
    { BigDec one = bd_from_long(1);
    BigDec n = bd_add(one, x);
    BigDec neg = bd_neg(x);
    BigDec d = bd_add(one, neg);
    BigDec q = bd_div(n, d);
    BigDec l = bd_ln(q);
    BigDec two = bd_from_long(2);
    BigDec r = bd_div(l, two);
    bd_free(&one); bd_free(&n); bd_free(&neg); bd_free(&d); bd_free(&q); bd_free(&l); bd_free(&two);
    return r;
} } }
static BigDec bd_mod(BigDec a, BigDec b) {
    if (!b.m.sign) { errf("error: modulo by zero"); return bd_from_long(0); }
    { BigDec q = bd_div(a, b);
    int frac = 0, neg = q.m.sign < 0;
    int lim = q.scale < q.m.n ? q.scale : q.m.n;
    { int i; for (i = 0; i < lim; i++) if (q.m.d[i]) { frac = 1; break; }
    }{ int id = q.m.n - q.scale;
    BigDec qi; bi_init(&qi.m); qi.scale = 0;
    if (id > 0) {
        bi_grow(&qi.m, id);
        { int i; for (i = 0; i < id; i++) qi.m.d[i] = q.m.d[i + q.scale];}
        qi.m.n = id; qi.m.sign = q.m.sign;
        bi_norm(&qi.m);
    }
    bd_free(&q);
    /* floor the quotient so the remainder takes the sign of the divisor */
    if (frac && neg) {
        BigDec one = bd_from_long(1);
        BigDec n = bd_sub(qi, one);
        bd_free(&qi); bd_free(&one); qi = n;
    }
    { BigDec prod = bd_mul(b, qi);
    BigDec r = bd_sub(a, prod);
    bd_free(&qi); bd_free(&prod);
    return r;
} } } }
static BigDec bd_deg2rad(BigDec x) {
    BigDec pi = bd_from_str(PI), n = bd_from_long(180);
    BigDec k = bd_div_full(pi, n, pi.scale + 8);
    BigDec r = bd_mul_full(x, k);
    bd_free(&pi); bd_free(&n); bd_free(&k);
    return r;
}
static BigDec bd_rad2deg(BigDec x) {
    BigDec pi = bd_from_str(PI), n = bd_from_long(180);
    BigDec k = bd_div(n, pi);
    BigDec r = bd_mul(x, k);
    bd_free(&pi); bd_free(&n); bd_free(&k);
    return r;
}
static BigInt bi_mod(const BigInt *a, const BigInt *b) {
    if (!b->sign) { errf("error: modulo by zero"); { BigInt z; bi_init(&z); return z; } }
    { BigInt q = bi_div(a, b);
    BigInt p = bi_mul(&q, b);
    BigInt negp = bi_clone(&p);
    if (negp.sign) negp.sign = -negp.sign;
    { BigInt r = bi_add(a, &negp);
    bi_free(&q); bi_free(&p); bi_free(&negp);
    return r;
} } }

static int bd_has_frac(const BigDec *a) {
    int lim = a->scale < a->m.n ? a->scale : a->m.n;
    { int i; for (i = 0; i < lim; i++) if (a->m.d[i]) return 1;
    }return 0;
}
static BigDec bd_abs(BigDec x) {
    BigDec r = bd_clone(&x);
    if (r.m.sign < 0) r.m.sign = 1;
    return r;
}
static BigDec bd_trunc(BigDec x) {
    BigDec r = bd_clone(&x);
    if (r.scale <= 0) return r;
    { int drop = r.scale;
    if (drop >= r.m.n) { bi_free(&r.m); bi_init(&r.m); r.scale = 0; return r; }
    { int i; for (i = 0; i < r.m.n - drop; i++) r.m.d[i] = r.m.d[i + drop];}
    r.m.n -= drop; r.scale = 0;
    bi_norm(&r.m);
    return r;
} }
static BigDec bd_floor(BigDec x) {
    int frac = bd_has_frac(&x);
    BigDec r = bd_trunc(x);
    if (frac && x.m.sign < 0) {
        BigDec one = bd_from_long(1);
        BigDec n = bd_sub(r, one);
        bd_free(&r); bd_free(&one);
        return n;
    }
    return r;
}
static BigDec bd_ceil(BigDec x) {
    BigDec nx = bd_neg(x);
    BigDec f = bd_floor(nx);
    BigDec r = bd_neg(f);
    bd_free(&nx); bd_free(&f);
    return r;
}
static BigDec bd_round_half(BigDec x) {
    int neg = x.m.sign < 0;
    BigDec ax = bd_abs(x);
    BigDec half = bd_from_str("0.5");
    BigDec s = bd_add(ax, half);
    BigDec t = bd_floor(s);
    bd_free(&ax); bd_free(&half); bd_free(&s);
    if (neg && t.m.sign) t.m.sign = -1;
    return t;
}
static BigDec bd_scale_exp(BigDec a, long exp) {
    if (exp > 1000000 || exp < -1000000) {
        errf("error: exponent too large");
        bd_free(&a);
        return bd_from_long(0);
    }
    if (!a.m.sign || exp == 0) return a;
    if (exp > 0) {
        if ((long)a.scale >= exp) { a.scale -= (int)exp; return a; }
        { int shift = (int)exp - a.scale;
        bd_shift(&a.m, shift);
        a.scale = 0;
        return a;
    } }
    { long ns = (long)a.scale - exp;
    a.scale = (int)ns;
    return a;
} }
static int bi_fits_long(const BigInt *a, long *out) {
    if (a->sign < 0 || a->n > 9) return 0;
    { long v = 0;
    { int i; for (i = a->n - 1; i >= 0; i--) v = v * 10 + a->d[i];}
    *out = a->n ? v : 0;
    return 1;
} }
static BigInt bi_ncr_k(const BigInt *n, long k) {
    BigInt res; bi_init(&res);
    if (k < 0 || n->sign < 0) { errf("error: nCr domain"); return res; }
    if (k == 0) { bi_set(&res, 1); return res; }
    { BigInt kk; bi_init(&kk); bi_set(&kk, k);
    if (!n->sign || bi_ucmp(n, &kk) < 0) { bi_free(&kk); return res; }
    bi_free(&kk);
    bi_set(&res, 1);
    { long i; for (i = 1; i <= k; i++) {
        BigInt d; bi_init(&d); bi_set(&d, k - i);
        if (d.sign) d.sign = -1;
        { BigInt factor = bi_add(n, &d);
        BigInt mul = bi_mul(&res, &factor);
        bi_free(&res); bi_free(&factor); bi_free(&d);
        { BigInt divs; bi_init(&divs); bi_set(&divs, i);
        res = bi_div(&mul, &divs);
        bi_free(&mul); bi_free(&divs);
    } } }}
    return res;
} }
static BigInt bi_npr_k(const BigInt *n, long k) {
    BigInt res; bi_init(&res);
    if (k < 0 || n->sign < 0) { errf("error: nPr domain"); return res; }
    if (k == 0) { bi_set(&res, 1); return res; }
    { BigInt kk; bi_init(&kk); bi_set(&kk, k);
    if (!n->sign || bi_ucmp(n, &kk) < 0) { bi_free(&kk); return res; }
    bi_free(&kk);
    bi_set(&res, 1);
    { long i; for (i = 0; i < k; i++) {
        BigInt d; bi_init(&d); bi_set(&d, i);
        if (d.sign) d.sign = -1;
        { BigInt factor = bi_add(n, &d);
        BigInt mul = bi_mul(&res, &factor);
        bi_free(&res); bi_free(&factor); bi_free(&d);
        res = mul;
    } }}
    return res;
} }
static BigDec bd_comb(BigDec n, BigDec k, int perm) {
    BigInt ni, ki;
    bi_init(&ni);
    bi_init(&ki);
    if (!bd_as_bigint(&n, &ni) || !bd_as_bigint(&k, &ki)) {
        errf("error: %s needs non-negative integers", perm ? "nPr" : "nCr");
        bi_free(&ni); bi_free(&ki);
        return bd_from_long(0);
    }
    { long kv = 0;
    if (!bi_fits_long(&ki, &kv) || kv > 1000000) {
        errf("error: %s second argument too large", perm ? "nPr" : "nCr");
        bi_free(&ni); bi_free(&ki);
        return bd_from_long(0);
    }
    { BigInt r = perm ? bi_npr_k(&ni, kv) : bi_ncr_k(&ni, kv);
    bi_free(&ni); bi_free(&ki);
    { BigDec o; o.m = r; o.scale = 0;
    return o;
} } } }

/* ---------- decimal parser ---------- */
static const char *dp;
static void dskip(void) { while (*dp && isspace((unsigned char)*dp)) dp++; }
static char *read_num(const char **pp) {
    const char *s = *pp;
    size_t n = 0, cap = 64;
    int dots = 0;
    char *buf = malloc(cap);
    if (!buf) { fprintf(stderr, "out of memory\n"); exit(1); }
    while (*s == '.' || isdigit((unsigned char)*s)) {
        if (*s == '.') {
            dots++;
            if (dots > 1) errf("error: extra decimal point");
        }
        if (n + 2 > cap) {
            cap *= 2;
            { char *nb = realloc(buf, cap);
            if (!nb) { fprintf(stderr, "out of memory\n"); exit(1); }
            buf = nb;
        } }
        buf[n++] = *s++;
    }
    buf[n] = 0;
    *pp = s;
    return buf;
}
static int has_digit(const char *s) {
    for (; *s; s++) if (isdigit((unsigned char)*s)) return 1;
    return 0;
}
static void dexpect_close(void) {
    dskip();
    if (*dp == ')') dp++;
    else errf("error: missing ')'");
}
static BigDec dparse_expr(void);
static BigDec dparse_unary(void);

static BigDec dparse_factor(void) {
    dskip();
    { BigDec v;
    if (*dp == '(') {
        dp++; v = dparse_expr(); dexpect_close();
    } else if (isalpha((unsigned char)*dp)) {
        char name[16] = {0}; int i = 0;
        while (isalnum((unsigned char)*dp) && i < 15) name[i++] = *dp++;
        dskip();
        if (!strcmp(name, "pi")) v = bd_from_str(PI);
        else if (!strcmp(name, "e")) v = bd_from_str(E);
        else if (!strcmp(name, "ln2")) v = bd_from_str(LN2);
        else if (!strcmp(name, "ln10")) v = bd_from_str(LN10);
        else if (!strcmp(name, "tau")) {
            BigDec pi = bd_from_str(PI), two = bd_from_long(2);
            v = bd_mul(two, pi); bd_free(&pi); bd_free(&two);
        } else if (!strcmp(name, "sqrt2")) {
            BigDec two = bd_from_long(2); v = bd_sqrt(two); bd_free(&two);
        } else if (!strcmp(name, "phi")) {
            BigDec one = bd_from_long(1), five = bd_from_long(5);
            BigDec s = bd_sqrt(five);
            BigDec n = bd_add(one, s);
            BigDec two = bd_from_long(2);
            v = bd_div(n, two);
            bd_free(&one); bd_free(&five); bd_free(&s); bd_free(&n); bd_free(&two);
        } else if (*dp == '(') {
            dp++;
            { BigDec arg = dparse_expr();
            dskip();
            if (!strcmp(name, "hypot")) {
                if (gerr) v = bd_from_long(0);
                else {
                    BigDec sum = bd_mul(arg, arg);
                    while (!gerr && *dp == ',') {
                        BigDec nxt;
                        dp++;
                        nxt = dparse_expr();
                        dskip();
                        if (!gerr) bd_add_square(&sum, nxt);
                        bd_free(&nxt);
                    }
                    if (gerr) { bd_free(&sum); v = bd_from_long(0); }
                    else {
                        dexpect_close();
                        v = bd_sqrt(sum);
                        bd_free(&sum);
                        bd_round_to(&v, gprec + 16);
                    }
                }
            } else if (!strcmp(name, "atan2") || !strcmp(name, "nCr") || !strcmp(name, "ncr")
                 || !strcmp(name, "nPr") || !strcmp(name, "npr")) {
                if (*dp == ',') {
                    dp++;
                    { BigDec arg2 = dparse_expr();
                    dexpect_close();
                    if (!strcmp(name, "atan2")) {
                        v = bd_atan2(arg, arg2);
                        if (use_degrees) { BigDec d = bd_rad2deg(v); bd_free(&v); v = d; }
                        bd_round_to(&v, gprec + 16);
                    } else {
                        v = bd_comb(arg, arg2, name[0] == 'n' && (name[1] == 'P' || name[1] == 'p'));
                    }
                    bd_free(&arg2);
                } } else {
                    errf("error: %s needs two arguments", name);
                    if (*dp == ')') dp++;
                    v = bd_from_long(0);
                }
            } else {
                dexpect_close();
                { BigDec in = arg;
                int conv = 0, rnd = 1;
                if (use_degrees && (!strcmp(name, "sin") || !strcmp(name, "cos") || !strcmp(name, "tan"))) {
                    in = bd_deg2rad(arg); conv = 1;
                }
                if (!strcmp(name, "exp")) v = bd_exp(in);
                else if (!strcmp(name, "ln") || !strcmp(name, "log")) v = bd_ln(in);
                else if (!strcmp(name, "log10")) v = bd_log10(in);
                else if (!strcmp(name, "log2")) v = bd_log2(in);
                else if (!strcmp(name, "sin")) v = bd_sin(in);
                else if (!strcmp(name, "cos")) v = bd_cos(in);
                else if (!strcmp(name, "tan")) v = bd_tan(in);
                else if (!strcmp(name, "asin")) v = bd_asin(in);
                else if (!strcmp(name, "acos")) v = bd_acos(in);
                else if (!strcmp(name, "atan")) v = bd_atan(in);
                else if (!strcmp(name, "sinh")) v = bd_sinh(in);
                else if (!strcmp(name, "cosh")) v = bd_cosh(in);
                else if (!strcmp(name, "tanh")) v = bd_tanh(in);
                else if (!strcmp(name, "asinh")) v = bd_asinh(in);
                else if (!strcmp(name, "acosh")) v = bd_acosh(in);
                else if (!strcmp(name, "atanh")) v = bd_atanh(in);
                else if (!strcmp(name, "sqrt")) v = bd_sqrt(in);
                else if (!strcmp(name, "cbrt")) v = bd_cbrt(in);
                else if (!strcmp(name, "abs")) { v = bd_abs(in); rnd = 0; }
                else if (!strcmp(name, "floor")) { v = bd_floor(in); rnd = 0; }
                else if (!strcmp(name, "ceil")) { v = bd_ceil(in); rnd = 0; }
                else if (!strcmp(name, "round")) { v = bd_round_half(in); rnd = 0; }
                else if (!strcmp(name, "fact") || !strcmp(name, "factorial")) {
                    rnd = 0;
                    { int n = 0;
                    if (bd_as_small_int(&in, &n) && n >= 0 && n <= FACT_MAX) {
                        BigInt f = bi_fact(n); v.m = f; v.scale = 0;
                    } else { errf("error: factorial domain"); v = bd_from_long(0); }
                } } else { errf("error: unknown function '%s'", name); v = bd_from_long(0); rnd = 0; }
                if (use_degrees && (!strcmp(name, "asin") || !strcmp(name, "acos") || !strcmp(name, "atan"))) {
                    BigDec d = bd_rad2deg(v); bd_free(&v); v = d;
                }
                if (rnd) bd_round_to(&v, gprec + 16);
                if (conv) bd_free(&in);
            } }
            bd_free(&arg);
        } } else { errf("error: unknown name '%s'", name); v = bd_from_long(0); }
    } else {
        if (!isdigit((unsigned char)*dp) && *dp != '.') {
            errf("error: missing operand");
            v = bd_from_long(0);
        } else {
            char *buf = read_num(&dp);
            if (!has_digit(buf)) {
                errf("error: missing operand");
                v = bd_from_long(0);
            } else v = bd_from_str(buf);
            free(buf);
            if (*dp == 'e' || *dp == 'E') {
                const char *save = dp;
                dp++;
                { int esign = 1;
                if (*dp == '+') dp++;
                else if (*dp == '-') { esign = -1; dp++; }
                if (isdigit((unsigned char)*dp)) {
                    long ev = 0; int over = 0;
                    while (isdigit((unsigned char)*dp)) {
                        ev = ev * 10 + (*dp++ - '0');
                        if (ev > 1000001) { over = 1; while (isdigit((unsigned char)*dp)) dp++; break; }
                    }
                    v = bd_scale_exp(v, over ? (esign < 0 ? -1000001 : 1000001) : esign * ev);
                } else dp = save;
            } }
        }
    }
    while (!gerr) {
        int n = 0;
        dskip();
        if (*dp != '!') break;
        dp++;
        if (bd_as_small_int(&v, &n) && n >= 0 && n <= FACT_MAX) {
            BigInt f;
            bd_free(&v);
            f = bi_fact(n);
            v.m = f;
            v.scale = 0;
        } else {
            errf("error: factorial domain");
            bd_free(&v);
            v = bd_from_long(0);
        }
    }
    return v;
} }
static BigDec dparse_power(void) {
    BigDec left = dparse_factor();
    dskip();
    if (*dp == '^') {
        dp++;
        { BigDec right = dparse_unary();
        BigDec r = bd_pow(left, right);
        bd_round_to(&r, gprec + 16);
        bd_free(&left); bd_free(&right); left = r;
    } }
    return left;
}
static BigDec dparse_unary(void) {
    int neg = 0;
    BigDec v;
    dskip();
    while (*dp == '+' || *dp == '-') {
        if (*dp == '-') neg = !neg;
        dp++;
        dskip();
    }
    v = dparse_power();
    if (neg) { BigDec n = bd_neg(v); bd_free(&v); v = n; }
    return v;
}
static BigDec dparse_term(void) {
    BigDec left = dparse_unary();
    while (1) {
        dskip();
        { char op = *dp;
        if (op != '*' && op != '/' && op != '%') break;
        dp++;
        { BigDec right = dparse_unary();
        BigDec r = (op == '*') ? bd_mul(left, right) : (op == '/') ? bd_div(left, right) : bd_mod(left, right);
        bd_free(&left); bd_free(&right); left = r;
    } } }
    return left;
}
static BigDec dparse_expr(void) {
    BigDec left = dparse_term();
    while (1) {
        dskip();
        { char op = *dp;
        if (op != '+' && op != '-') break;
        dp++;
        { BigDec right = dparse_term();
        BigDec r = (op == '+') ? bd_add(left, right) : bd_sub(left, right);
        bd_free(&left); bd_free(&right); left = r;
    } } }
    return left;
}

/* ---------- exact rationals (reduced num/den; decimals only when needed) ---------- */
typedef struct {
    int is_dec;
    BigInt n, d;
    BigDec dec;
} Val;

static const char *xp;

static Val val_zero(void);
static void rat_norm(BigInt *n, BigInt *d);

static void val_free(Val *v) {
    bi_free(&v->n); bi_free(&v->d); bd_free(&v->dec);
}
static Val val_from_dec(BigDec d) {
    Val v;
    v.is_dec = 1;
    bi_init(&v.n); bi_init(&v.d);
    v.dec = d;
    return v;
}
static Val val_from_rat_owned(BigInt n, BigInt d) {
    rat_norm(&n, &d);
    { Val v;
    v.is_dec = 0;
    v.n = n; v.d = d;
    bi_init(&v.dec.m); v.dec.scale = 0;
    return v;
} }
static Val val_zero(void) {
    BigInt z, o; bi_init(&z); bi_init(&o);
    bi_set(&z, 0); bi_set(&o, 1);
    return val_from_rat_owned(z, o);
}
static BigInt bi_gcd(const BigInt *a, const BigInt *b) {
    BigInt x = bi_clone(a), y = bi_clone(b);
    if (x.sign < 0) x.sign = 1;
    if (y.sign < 0) y.sign = 1;
    while (y.sign) {
        BigInt r = bi_mod(&x, &y);
        bi_free(&x); x = y; y = r;
    }
    bi_free(&y);
    if (!x.sign) bi_set(&x, 1);
    return x;
}
static void rat_norm(BigInt *n, BigInt *d) {
    if (!d->sign) {
        errf("error: division by zero");
        bi_free(n); bi_free(d);
        bi_set(n, 0); bi_set(d, 1);
        return;
    }
    if (d->sign < 0) {
        d->sign = 1;
        if (n->sign) n->sign = -n->sign;
    }
    if (!n->sign) {
        bi_free(d);
        bi_set(d, 1);
        return;
    }
    { BigInt g = bi_gcd(n, d);
    BigInt nn = bi_div(n, &g);
    BigInt dd = bi_div(d, &g);
    bi_free(n); bi_free(d); bi_free(&g);
    *n = nn; *d = dd;
} }
static int rat_is_int(const Val *v) {
    return !v->is_dec && v->d.sign && v->d.n == 1 && v->d.d[0] == 1;
}
static BigDec val_as_dec(const Val *v) {
    if (v->is_dec) return bd_clone(&v->dec);
    { BigDec a, b;
    a.m = bi_clone(&v->n); a.scale = 0;
    b.m = bi_clone(&v->d); b.scale = 0;
    { BigDec r = bd_div(a, b);
    bi_free(&a.m); bi_free(&b.m);
    return r;
} } }
static void val_print(SBuf *o, const Val *v) {
    if (v->is_dec) { bd_print(o, &v->dec); return; }
    bi_print(o, &v->n);
    if (!(v->d.n == 1 && v->d.d && v->d.d[0] == 1)) {
        sb_putc(o, '/');
        bi_print(o, &v->d);
    }
}
static Val val_add(const Val *a, const Val *b) {
    if (!a->is_dec && !b->is_dec) {
        BigInt ad = bi_mul(&a->n, &b->d);
        BigInt bc = bi_mul(&b->n, &a->d);
        BigInt num = bi_add(&ad, &bc);
        BigInt den = bi_mul(&a->d, &b->d);
        bi_free(&ad); bi_free(&bc);
        return val_from_rat_owned(num, den);
    }
    { BigDec da = val_as_dec(a), db = val_as_dec(b);
    BigDec r = bd_add(da, db);
    bd_free(&da); bd_free(&db);
    return val_from_dec(r);
} }
static Val val_sub(const Val *a, const Val *b) {
    if (!a->is_dec && !b->is_dec) {
        BigInt nb = bi_clone(&b->n);
        if (nb.sign) nb.sign = -nb.sign;
        { BigInt ad = bi_mul(&a->n, &b->d);
        BigInt bc = bi_mul(&nb, &a->d);
        BigInt num = bi_add(&ad, &bc);
        BigInt den = bi_mul(&a->d, &b->d);
        bi_free(&nb); bi_free(&ad); bi_free(&bc);
        return val_from_rat_owned(num, den);
    } }
    { BigDec da = val_as_dec(a), db = val_as_dec(b);
    BigDec r = bd_sub(da, db);
    bd_free(&da); bd_free(&db);
    return val_from_dec(r);
} }
static Val val_mul(const Val *a, const Val *b) {
    if (!a->is_dec && !b->is_dec) {
        BigInt num = bi_mul(&a->n, &b->n);
        BigInt den = bi_mul(&a->d, &b->d);
        return val_from_rat_owned(num, den);
    }
    { BigDec da = val_as_dec(a), db = val_as_dec(b);
    BigDec r = bd_mul(da, db);
    bd_free(&da); bd_free(&db);
    return val_from_dec(r);
} }
static Val val_divv(const Val *a, const Val *b) {
    if ((!b->is_dec && !b->n.sign) || (b->is_dec && bd_is_zero(&b->dec))) {
        errf("error: division by zero");
        return val_zero();
    }
    if (!a->is_dec && !b->is_dec) {
        BigInt num = bi_mul(&a->n, &b->d);
        BigInt den = bi_mul(&a->d, &b->n);
        return val_from_rat_owned(num, den);
    }
    { BigDec da = val_as_dec(a), db = val_as_dec(b);
    BigDec r = bd_div(da, db);
    bd_free(&da); bd_free(&db);
    return val_from_dec(r);
} }
static Val val_neg(const Val *a) {
    if (a->is_dec) return val_from_dec(bd_neg(a->dec));
    { BigInt n = bi_clone(&a->n);
    if (n.sign) n.sign = -n.sign;
    return val_from_rat_owned(n, bi_clone(&a->d));
} }
static Val val_absv(const Val *a) {
    if (a->is_dec) return val_from_dec(bd_abs(a->dec));
    { BigInt n = bi_clone(&a->n);
    if (n.sign < 0) n.sign = 1;
    return val_from_rat_owned(n, bi_clone(&a->d));
} }
static Val val_floor(const Val *a) {
    if (a->is_dec) return val_from_dec(bd_floor(a->dec));
    { BigInt q = bi_div(&a->n, &a->d);
    BigInt prod = bi_mul(&q, &a->d);
    BigInt negp = bi_clone(&prod);
    if (negp.sign) negp.sign = -negp.sign;
    { BigInt rem = bi_add(&a->n, &negp);
    int frac = rem.sign != 0;
    bi_free(&prod); bi_free(&negp); bi_free(&rem);
    if (frac && a->n.sign < 0) {
        BigInt one; bi_init(&one); bi_set(&one, 1);
        one.sign = -1;
        { BigInt nq = bi_add(&q, &one);
        bi_free(&q); bi_free(&one); q = nq;
    } }
    { BigInt one; bi_init(&one); bi_set(&one, 1);
    return val_from_rat_owned(q, one);
} } } }
static Val val_ceil(const Val *a) {
    Val nx = val_neg(a);
    Val f = val_floor(&nx);
    Val r = val_neg(&f);
    val_free(&nx); val_free(&f);
    return r;
}
static Val val_roundv(const Val *a) {
    if (a->is_dec) return val_from_dec(bd_round_half(a->dec));
    { int neg = a->n.sign < 0;
    BigInt an = bi_clone(&a->n);
    if (an.sign < 0) an.sign = 1;
    { BigInt two; bi_init(&two); bi_set(&two, 2);
    { BigInt num2 = bi_mul(&an, &two);
    BigInt sum = bi_add(&num2, &a->d);
    BigInt den2 = bi_mul(&a->d, &two);
    BigInt q = bi_div(&sum, &den2);
    bi_free(&an); bi_free(&two); bi_free(&num2); bi_free(&sum); bi_free(&den2);
    if (neg && q.sign) q.sign = -1;
    { BigInt one; bi_init(&one); bi_set(&one, 1);
    return val_from_rat_owned(q, one);
} } } } }
static Val val_mod(const Val *a, const Val *b) {
    if ((!b->is_dec && !b->n.sign) || (b->is_dec && bd_is_zero(&b->dec))) {
        errf("error: modulo by zero");
        return val_zero();
    }
    if (!a->is_dec && !b->is_dec) {
        Val q = val_divv(a, b);
        Val f = val_floor(&q);
        Val p = val_mul(b, &f);
        Val r = val_sub(a, &p);
        val_free(&q); val_free(&f); val_free(&p);
        return r;
    }
    { BigDec da = val_as_dec(a), db = val_as_dec(b);
    BigDec r = bd_mod(da, db);
    bd_free(&da); bd_free(&db);
    return val_from_dec(r);
} }
static int val_small_int(const Val *v, long *out) {
    if (v->is_dec) {
        int n;
        if (!bd_as_small_int(&v->dec, &n)) return 0;
        *out = n;
        return 1;
    }
    if (!rat_is_int(v)) return 0;
    if (!v->n.sign) { *out = 0; return 1; }
    if (v->n.n > 9) return 0;
    { long mag = 0;
    { int i; for (i = v->n.n - 1; i >= 0; i--) mag = mag * 10 + v->n.d[i];}
    *out = v->n.sign < 0 ? -mag : mag;
    return 1;
} }
static int bi_mag_long(const BigInt *a, long *out) {
    BigInt t = bi_clone(a);
    int ok;
    if (t.sign < 0) t.sign = 1;
    ok = bi_fits_long(&t, out);
    bi_free(&t);
    return ok;
}
static BigInt bi_iroot(const BigInt *a, int n, int *exact) {
    BigInt x, ax;
    int digs, i, steps;
    *exact = 0;
    bi_init(&x);
    if (n <= 0 || !a->sign) { if (n > 0) *exact = 1; return x; }
    if (n == 1) { *exact = 1; return bi_clone(a); }
    ax = bi_clone(a);
    if (ax.sign < 0) ax.sign = 1;
    digs = (ax.n + n - 1) / n;
    if (digs < 1) digs = 1;
    bi_grow(&x, digs + 1);
    for (i = 0; i <= digs; i++) x.d[i] = 0;
    x.d[digs] = 1;
    x.n = digs + 1;
    x.sign = 1;
    for (steps = 0; steps < ax.n + 8; steps++) {
        BigInt pw = bi_pow_int(&x, n - 1);
        BigInt q, scaled, sum, nb, nxt;
        int cmp;
        if (!pw.sign) { bi_free(&pw); break; }
        q = bi_div(&ax, &pw);
        scaled = bi_mul_small(&x, n - 1);
        sum = bi_add(&scaled, &q);
        bi_init(&nb); bi_set(&nb, n);
        nxt = bi_div(&sum, &nb);
        bi_free(&pw); bi_free(&q); bi_free(&scaled); bi_free(&sum); bi_free(&nb);
        if (!nxt.sign) bi_set(&nxt, 1);
        cmp = bi_ucmp(&nxt, &x);
        if (cmp >= 0) { bi_free(&nxt); break; }
        bi_free(&x); x = nxt;
    }
    for (steps = 0; steps < ax.n + 8; steps++) {
        BigInt one, xp, pw;
        int c;
        bi_init(&one); bi_set(&one, 1);
        xp = bi_add(&x, &one);
        pw = bi_pow_int(&xp, n);
        c = bi_ucmp(&pw, &ax);
        bi_free(&one); bi_free(&xp); bi_free(&pw);
        if (c > 0) break;
        { BigInt one2, nx;
        bi_init(&one2); bi_set(&one2, 1);
        nx = bi_add(&x, &one2);
        bi_free(&x); bi_free(&one2); x = nx;
        }
    }
    { BigInt pw = bi_pow_int(&x, n);
    *exact = bi_ucmp(&pw, &ax) == 0;
    bi_free(&pw);
    }
    bi_free(&ax);
    return x;
}
static Val val_pow(const Val *b, const Val *e) {
    long ei;
    if (val_small_int(e, &ei) && ei >= -1000000 && ei <= 1000000) {
        if (!b->is_dec) {
            int nexp = ei < 0 ? (int)-ei : (int)ei;
            BigInt nr = bi_pow_int(&b->n, nexp);
            BigInt dr = bi_pow_int(&b->d, nexp);
            if (ei < 0) { BigInt t = nr; nr = dr; dr = t; }
            return val_from_rat_owned(nr, dr);
        }
        { BigDec db = val_as_dec(b);
        BigDec r = bd_pow_int(db, (int)ei);
        bd_free(&db);
        bd_round_to(&r, gprec + 16);
        return val_from_dec(r);
    } }
    if (!b->is_dec && !e->is_dec) {
        long pv, qv;
        if (bi_mag_long(&e->n, &pv) && bi_mag_long(&e->d, &qv) && qv > 1 && qv <= 10000 && pv <= 10000) {
            int negbase = b->n.sign < 0;
            int negexp = e->n.sign < 0;
            if (negexp) pv = -pv;
            if (negbase && (qv % 2) == 0) {
                errf("error: negative base with non-integer exponent");
                return val_zero();
            }
            if (pv >= -10000) {
                int ap = pv < 0 ? (int)-pv : (int)pv;
                int exactn = 0, exactd = 0;
                BigInt an = bi_clone(&b->n);
                BigInt ad = bi_clone(&b->d);
                BigInt np, dpw, rn, rd;
                if (an.sign < 0) an.sign = 1;
                if (ad.sign < 0) ad.sign = 1;
                np = bi_pow_int(&an, ap);
                dpw = bi_pow_int(&ad, ap);
                rn = bi_iroot(&np, (int)qv, &exactn);
                rd = bi_iroot(&dpw, (int)qv, &exactd);
                bi_free(&an); bi_free(&ad); bi_free(&np); bi_free(&dpw);
                if (exactn && exactd) {
                    if (pv < 0) { BigInt t = rn; rn = rd; rd = t; }
                    if (negbase && (pv & 1) && rn.sign) rn.sign = -rn.sign;
                    return val_from_rat_owned(rn, rd);
                }
                bi_free(&rn); bi_free(&rd);
            }
        }
    }
    { BigDec db = val_as_dec(b), de = val_as_dec(e);
    BigDec r = bd_pow(db, de);
    bd_free(&db); bd_free(&de);
    bd_round_to(&r, gprec + 16);
    return val_from_dec(r);
} }
static Val val_fact(const Val *a) {
    long n = 0;
    if (!val_small_int(a, &n) || n < 0 || n > FACT_MAX) {
        errf("error: factorial domain");
        return val_zero();
    }
    { BigInt f = bi_fact((int)n);
    BigInt one; bi_init(&one); bi_set(&one, 1);
    return val_from_rat_owned(f, one);
} }
static Val val_call2(const char *name, const Val *a, const Val *b) {
    if (!strcmp(name, "nCr") || !strcmp(name, "ncr") || !strcmp(name, "nPr") || !strcmp(name, "npr")) {
        int perm = (name[1] == 'P' || name[1] == 'p');
        if (!a->is_dec && !b->is_dec && rat_is_int(a) && rat_is_int(b)) {
            long kv;
            if (a->n.sign < 0 || b->n.sign < 0 || !bi_fits_long(&b->n, &kv) || kv > 1000000) {
                errf("error: %s domain", perm ? "nPr" : "nCr");
                return val_zero();
            }
            { BigInt r = perm ? bi_npr_k(&a->n, kv) : bi_ncr_k(&a->n, kv);
            BigInt one; bi_init(&one); bi_set(&one, 1);
            return val_from_rat_owned(r, one);
        } }
        { BigDec dn = val_as_dec(a), dk = val_as_dec(b);
        BigDec r = bd_comb(dn, dk, perm);
        bd_free(&dn); bd_free(&dk);
        return val_from_dec(r);
    } }
    if (!strcmp(name, "atan2")) {
        BigDec y = val_as_dec(a), x = val_as_dec(b);
        BigDec v = bd_atan2(y, x);
        bd_free(&y); bd_free(&x);
        if (use_degrees) { BigDec d = bd_rad2deg(v); bd_free(&v); v = d; }
        bd_round_to(&v, gprec + 16);
        return val_from_dec(v);
    }
    errf("error: unknown function '%s'", name);
    return val_zero();
}
static Val val_call1(const char *name, const Val *arg) {
    if (!strcmp(name, "abs")) return val_absv(arg);
    if (!strcmp(name, "floor")) return val_floor(arg);
    if (!strcmp(name, "ceil")) return val_ceil(arg);
    if (!strcmp(name, "round")) return val_roundv(arg);
    if (!strcmp(name, "fact") || !strcmp(name, "factorial")) return val_fact(arg);
    { BigDec in = val_as_dec(arg);
    if (use_degrees && (!strcmp(name, "sin") || !strcmp(name, "cos") || !strcmp(name, "tan"))) {
        BigDec r = bd_deg2rad(in); bd_free(&in); in = r;
    }
    { BigDec v;
    if (!strcmp(name, "exp")) v = bd_exp(in);
    else if (!strcmp(name, "ln") || !strcmp(name, "log")) v = bd_ln(in);
    else if (!strcmp(name, "log10")) v = bd_log10(in);
    else if (!strcmp(name, "log2")) v = bd_log2(in);
    else if (!strcmp(name, "sin")) v = bd_sin(in);
    else if (!strcmp(name, "cos")) v = bd_cos(in);
    else if (!strcmp(name, "tan")) v = bd_tan(in);
    else if (!strcmp(name, "asin")) v = bd_asin(in);
    else if (!strcmp(name, "acos")) v = bd_acos(in);
    else if (!strcmp(name, "atan")) v = bd_atan(in);
    else if (!strcmp(name, "sinh")) v = bd_sinh(in);
    else if (!strcmp(name, "cosh")) v = bd_cosh(in);
    else if (!strcmp(name, "tanh")) v = bd_tanh(in);
    else if (!strcmp(name, "asinh")) v = bd_asinh(in);
    else if (!strcmp(name, "acosh")) v = bd_acosh(in);
    else if (!strcmp(name, "atanh")) v = bd_atanh(in);
    else if (!strcmp(name, "sqrt")) v = bd_sqrt(in);
    else if (!strcmp(name, "cbrt")) v = bd_cbrt(in);
    else { errf("error: unknown function '%s'", name); v = bd_from_long(0); }
    bd_free(&in);
    if (use_degrees && (!strcmp(name, "asin") || !strcmp(name, "acos") || !strcmp(name, "atan"))) {
        BigDec d = bd_rad2deg(v); bd_free(&v); v = d;
    }
    bd_round_to(&v, gprec + 16);
    return val_from_dec(v);
} } }
static Val val_from_digits(const char *s, int neg, long exp) {
    int tn = 0, scale = 0, dot = 0, seen = 0;
    { const char *p; for (p = s; *p; p++) {
        if (*p == '.') { dot = 1; continue; }
        if (!isdigit((unsigned char)*p)) break;
        tn++;
        if (dot) scale++;
        seen = 1;
    }}
    { BigInt num; bi_init(&num);
    if (!seen) bi_set(&num, 0);
    else {
        bi_grow(&num, tn);
        { int k = tn;
        { const char *p; for (p = s; *p && k > 0; p++) {
            if (*p == '.') continue;
            if (!isdigit((unsigned char)*p)) break;
            num.d[--k] = *p - '0';
        }}
        num.n = tn; num.sign = 1;
        bi_norm(&num);
        if (neg && num.sign) num.sign = -1;
    } }
    { long shift = (long)scale - exp;
    if (shift > 1000000 || shift < -1000000) {
        errf("error: exponent too large");
        bi_free(&num);
        return val_zero();
    }
    { BigInt den; bi_init(&den);
    if (shift == 0) bi_set(&den, 1);
    else if (shift > 0) {
        BigInt ten; bi_init(&ten); bi_set(&ten, 10);
        { BigInt p10 = bi_pow_int(&ten, (int)shift);
        bi_free(&ten); bi_free(&den); den = p10;
    } } else {
        BigInt ten; bi_init(&ten); bi_set(&ten, 10);
        { BigInt p10 = bi_pow_int(&ten, (int)(-shift));
        BigInt nn = bi_mul(&num, &p10);
        bi_free(&num); bi_free(&ten); bi_free(&p10);
        num = nn;
        bi_set(&den, 1);
    } }
    return val_from_rat_owned(num, den);
} } } }

static void xskip(void) { while (*xp && isspace((unsigned char)*xp)) xp++; }
static void xexpect_close(void) {
    xskip();
    if (*xp == ')') xp++;
    else errf("error: missing ')'");
}
static Val xparse_expr(void);
static Val xparse_atom(void) {
    xskip();
    if (*xp == '(') {
        xp++;
        { Val v = xparse_expr();
        xexpect_close();
        return v;
    } }
    if (isalpha((unsigned char)*xp)) {
        char name[32] = {0}; int i = 0;
        while (isalnum((unsigned char)*xp) && i < 31) name[i++] = *xp++;
        xskip();
        if (!strcmp(name, "pi")) return val_from_dec(bd_from_str(PI));
        if (!strcmp(name, "e")) return val_from_dec(bd_from_str(E));
        if (!strcmp(name, "ln2")) return val_from_dec(bd_from_str(LN2));
        if (!strcmp(name, "ln10")) return val_from_dec(bd_from_str(LN10));
        if (!strcmp(name, "tau")) {
            BigDec pi = bd_from_str(PI), two = bd_from_long(2);
            BigDec v = bd_mul(two, pi);
            bd_free(&pi); bd_free(&two);
            return val_from_dec(v);
        }
        if (!strcmp(name, "sqrt2")) {
            BigDec two = bd_from_long(2);
            BigDec v = bd_sqrt(two);
            bd_free(&two);
            return val_from_dec(v);
        }
        if (!strcmp(name, "phi")) {
            BigDec one = bd_from_long(1), five = bd_from_long(5);
            BigDec s = bd_sqrt(five);
            BigDec n = bd_add(one, s);
            BigDec two = bd_from_long(2);
            BigDec v = bd_div(n, two);
            bd_free(&one); bd_free(&five); bd_free(&s); bd_free(&n); bd_free(&two);
            return val_from_dec(v);
        }
        if (*xp == '(') {
            xp++;
            { Val arg = xparse_expr();
            xskip();
            if (!strcmp(name, "hypot")) {
                BigDec dx, sum;
                if (gerr) { val_free(&arg); return val_zero(); }
                dx = val_as_dec(&arg);
                sum = bd_mul(dx, dx);
                bd_free(&dx);
                while (!gerr && *xp == ',') {
                    Val nxt;
                    BigDec dn;
                    xp++;
                    nxt = xparse_expr();
                    xskip();
                    if (!gerr) {
                        dn = val_as_dec(&nxt);
                        bd_add_square(&sum, dn);
                        bd_free(&dn);
                    }
                    val_free(&nxt);
                }
                val_free(&arg);
                if (gerr) { bd_free(&sum); return val_zero(); }
                xexpect_close();
                { BigDec r = bd_sqrt(sum);
                bd_free(&sum);
                bd_round_to(&r, gprec + 16);
                return val_from_dec(r);
                }
            }
            if (!strcmp(name, "atan2") || !strcmp(name, "nCr") || !strcmp(name, "ncr")
                 || !strcmp(name, "nPr") || !strcmp(name, "npr")) {
                if (*xp == ',') {
                xp++;
                { Val arg2 = xparse_expr();
                xexpect_close();
                { Val r = val_call2(name, &arg, &arg2);
                val_free(&arg); val_free(&arg2);
                return r;
                } } }
                errf("error: %s needs two arguments", name);
                if (*xp == ')') xp++;
                val_free(&arg);
                return val_zero();
            }
            xexpect_close();
            { Val r = val_call1(name, &arg);
            val_free(&arg);
            return r;
        } } }
        errf("error: unknown name '%s'", name);
        return val_zero();
    }
    if (!isdigit((unsigned char)*xp) && *xp != '.') {
        errf("error: missing operand");
        return val_zero();
    }
    { char *buf = read_num(&xp);
    if (!has_digit(buf)) {
        free(buf);
        errf("error: missing operand");
        return val_zero();
    }
    { long ev = 0; int esign = 1, over = 0, have_e = 0;
    if (*xp == 'e' || *xp == 'E') {
        const char *save = xp;
        xp++;
        if (*xp == '+') xp++;
        else if (*xp == '-') { esign = -1; xp++; }
        if (isdigit((unsigned char)*xp)) {
            have_e = 1;
            while (isdigit((unsigned char)*xp)) {
                ev = ev * 10 + (*xp++ - '0');
                if (ev > 1000001) { over = 1; while (isdigit((unsigned char)*xp)) xp++; break; }
            }
        } else xp = save;
    }
    { long exp = have_e ? (over ? (esign < 0 ? -1000001 : 1000001) : esign * ev) : 0;
    Val v = val_from_digits(buf[0] ? buf : "0", 0, exp);
    free(buf);
    return v;
} } } }
static Val xparse_unary(void);
static Val xparse_factor(void) {
    xskip();
    { Val v = xparse_atom();
    while (1) {
        xskip();
        if (*xp != '!') break;
        xp++;
        { Val f = val_fact(&v);
        val_free(&v); v = f;
    } }
    return v;
} }
static Val xparse_power(void) {
    Val left = xparse_factor();
    xskip();
    if (*xp == '^') {
        xp++;
        { Val right = xparse_unary();
        Val r = val_pow(&left, &right);
        val_free(&left); val_free(&right); left = r;
    } }
    return left;
}
static Val xparse_unary(void) {
    int neg = 0;
    Val v;
    xskip();
    while (*xp == '+' || *xp == '-') {
        if (*xp == '-') neg = !neg;
        xp++;
        xskip();
    }
    v = xparse_power();
    if (neg) { Val n = val_neg(&v); val_free(&v); v = n; }
    return v;
}
static Val xparse_term(void) {
    Val left = xparse_unary();
    while (1) {
        xskip();
        { char op = *xp;
        if (op != '*' && op != '/' && op != '%') break;
        xp++;
        { Val right = xparse_unary();
        Val r = (op == '*') ? val_mul(&left, &right) : (op == '/') ? val_divv(&left, &right) : val_mod(&left, &right);
        val_free(&left); val_free(&right); left = r;
    } } }
    return left;
}
static Val xparse_expr(void) {
    Val left = xparse_term();
    while (1) {
        xskip();
        { char op = *xp;
        if (op != '+' && op != '-') break;
        xp++;
        { Val right = xparse_term();
        Val r = (op == '+') ? val_add(&left, &right) : val_sub(&left, &right);
        val_free(&left); val_free(&right); left = r;
    } } }
    return left;
}

static char *last_result;
static char *shown_result;
#define HIST_MAX 100
static char *history[HIST_MAX];
static int hist_count, hist_next;

typedef struct { char name[64]; char *val; } Var;
static Var vars[128];
static int nvars;

static int is_reserved(const char *s) {
    static const char *r[] = {
        "ans","pi","e","phi","tau","ln2","ln10","sqrt2",
        "sin","cos","tan","asin","acos","atan","atan2",
        "sinh","cosh","tanh","asinh","acosh","atanh",
        "exp","ln","log","log10","log2","sqrt","cbrt","hypot",
        "abs","floor","ceil","round","fact","factorial",
        "nCr","ncr","nPr","npr",
        "deg","rad","exact","approx","decimal","fraction",
        "quit","exit","help","history","hist", NULL
    };
    { int i; for (i = 0; r[i]; i++) if (!strcmp(s, r[i])) return 1;
    }return 0;
}
static void var_set(const char *name, const char *val) {
    { int i; for (i = 0; i < nvars; i++) if (!strcmp(vars[i].name, name)) {
        free(vars[i].val); vars[i].val = xstrdup(val ? val : "0"); return;
    }
    }if (nvars >= 128) { errf("error: too many variables"); return; }
    { int ni = 0;
    for (; name[ni] && ni < 63; ni++) vars[nvars].name[ni] = name[ni];
    vars[nvars].name[ni] = 0; }
    vars[nvars].val = xstrdup(val ? val : "0");
    nvars++;
}
static const char *var_get(const char *name) {
    if (!strcmp(name, "ans")) return last_result ? last_result : "0";
    { int i; for (i = 0; i < nvars; i++) if (!strcmp(vars[i].name, name)) return vars[i].val;
    }return NULL;
}
static int is_assign(const char *s, char *name, const char **rhs) {
    while (*s && isspace((unsigned char)*s)) s++;
    if (!isalpha((unsigned char)*s) && *s != '_') return 0;
    { int i = 0;
    while ((isalnum((unsigned char)*s) || *s == '_') && i < 63) name[i++] = *s++;
    name[i] = 0;
    if ((isalnum((unsigned char)*s) || *s == '_')) return 0;
    while (*s && isspace((unsigned char)*s)) s++;
    if (*s != '=' || s[1] == '=') return 0;
    *rhs = s + 1;
    return 1;
} }
static char *expand_names(const char *src) {
    size_t n = 0, cap = 64;
    char *s = malloc(cap);
    s[0] = 0;
    while (*src) {
        if (isalpha((unsigned char)*src) || *src == '_') {
            const char *st = src;
            char name[64]; int i = 0;
            while ((isalnum((unsigned char)*src) || *src == '_') && i < 63) name[i++] = *src++;
            name[i] = 0;
            { const char *val = (i < 63) ? var_get(name) : NULL;
            const char *add = val ? val : st;
            size_t len = val ? strlen(val) : (size_t)(src - st);
            int wrap = val != NULL;
            size_t need = len + (wrap ? 2 : 0);
            if (n + need + 1 > cap) {
                while (n + need + 1 > cap) cap *= 2;
                s = realloc(s, cap);
            }
            if (wrap) s[n++] = '(';
            memcpy(s + n, add, len); n += len;
            if (wrap) s[n++] = ')';
            s[n] = 0;
            if (!val) { /* st already consumed via src */ }
        } } else {
            if (n + 2 > cap) { cap *= 2; s = realloc(s, cap); }
            s[n++] = *src++;
            s[n] = 0;
        }
    }
    return s;
}

static char *eval_computed(const char *expr_in) {
    char *buf = expand_names(expr_in);
    gerr = 0;
    if (use_exact) {
        xp = buf;
        { Val r = xparse_expr();
        xskip();
        if (*xp) errf("error: trailing input");
        if (!gerr) {
            SBuf out; sb_init(&out);
            val_print(&out, &r);
            free(last_result);
            last_result = sb_take(&out);
            free(shown_result);
            shown_result = NULL;
            if (!r.is_dec && print_decimal) {
                SBuf decs;
                BigDec dec;
                sb_init(&decs);
                dec = val_as_dec(&r);
                bd_print(&decs, &dec);
                bd_free(&dec);
                shown_result = sb_take(&decs);
            } else if (!r.is_dec && !rat_is_int(&r)) {
                SBuf decs;
                BigDec dec;
                sb_init(&decs);
                dec = val_as_dec(&r);
                sb_puts(&decs, last_result);
                sb_puts(&decs, " = ");
                bd_print(&decs, &dec);
                bd_free(&dec);
                shown_result = sb_take(&decs);
            }
            free(history[hist_next]);
            history[hist_next] = xstrdup(last_result);
            hist_next = (hist_next + 1) % HIST_MAX;
            if (hist_count < HIST_MAX) hist_count++;
        }
        val_free(&r);
    } } else {
        dp = buf;
        { BigDec r = dparse_expr();
        dskip();
        if (*dp) errf("error: trailing input");
        if (!gerr) {
            SBuf out; sb_init(&out);
            bd_print(&out, &r);
            free(last_result);
            last_result = sb_take(&out);
            free(shown_result);
            shown_result = NULL;
            free(history[hist_next]);
            history[hist_next] = xstrdup(last_result);
            hist_next = (hist_next + 1) % HIST_MAX;
            if (hist_count < HIST_MAX) hist_count++;
        }
        bd_free(&r);
    } }
    free(buf);
    if (gerr) return gerr_msg;
    if (shown_result) return shown_result;
    return last_result ? last_result : "0";
}

static char *eval_expr(const char *expr_in) {
    char name[64];
    const char *rhs = NULL;
    if (is_assign(expr_in, name, &rhs)) {
        if (is_reserved(name)) {
            gerr = 0;
            errf("error: cannot assign to '%s'", name);
            return gerr_msg;
        }
        { char *r = eval_computed(rhs);
        if (gerr) return r;
        var_set(name, last_result);
        return r;
    } }
    return eval_computed(expr_in);
}

static char *read_line(FILE *in) {
    size_t n = 0, cap = 64;
    char *s = (char *)malloc(cap);
    int c;
    if (!s) { fprintf(stderr, "out of memory\n"); exit(1); }
    while ((c = fgetc(in)) != EOF && c != '\n') {
        if (c == '\r') continue;
        if (n + 2 > cap) {
            cap *= 2;
            { char *ns = (char *)realloc(s, cap);
            if (!ns) { fprintf(stderr, "out of memory\n"); exit(1); }
            s = ns;
        } }
        s[n++] = (char)c;
    }
    if (c == EOF && n == 0) { free(s); return NULL; }
    s[n] = 0;
    return s;
}
static void interactive(void) {
    printf("Arbitrary-precision calculator (quit to exit, help for commands)\n");
    if (use_exact) printf("exact rational mode (approx to leave)\n");
    else printf("approximate decimal mode (exact to leave)\n");
    if (use_degrees) printf("degree mode\n");
    if (print_decimal) printf("decimal output (fraction to leave)\n");
    printf("> ");
    for (;;) {
        char *line = read_line(stdin);
        if (!line) break;
        if (!strcmp(line, "quit") || !strcmp(line, "exit")) { free(line); break; }
        if (!strcmp(line, "deg")) { use_degrees = 1; printf("degree mode\n> "); free(line); continue; }
        if (!strcmp(line, "rad")) { use_degrees = 0; printf("radian mode\n> "); free(line); continue; }
        if (!strcmp(line, "exact")) { use_exact = 1; printf("exact rational mode\n> "); free(line); continue; }
        if (!strcmp(line, "approx")) { use_exact = 0; printf("approximate decimal mode\n> "); free(line); continue; }
        if (!strcmp(line, "decimal")) { print_decimal = 1; printf("decimal output\n> "); free(line); continue; }
        if (!strcmp(line, "fraction")) { print_decimal = 0; printf("fraction output\n> "); free(line); continue; }
        if (!strcmp(line, "history") || !strcmp(line, "hist")) {
            int start = (hist_count < HIST_MAX) ? 0 : hist_next;
            { int i; for (i = 0; i < hist_count; i++)
                printf("%2d: %s\n", i + 1, history[(start + i) % HIST_MAX]);}
            printf("> ");
            free(line);
            continue;
        }
        if (!strcmp(line, "help")) {
            printf("ops: + - * / %% ^ !\n");
            printf("funcs: sqrt cbrt abs floor ceil round exp ln log log10 log2\n");
            printf("       sin cos tan asin acos atan atan2 sinh cosh tanh asinh acosh atanh\n");
            printf("       fact nCr nPr\n");
            printf("       hypot(a, b, ...)  sqrt of the sum of squares, any number of arguments\n");
            printf("const: pi e phi tau ln2 ln10 sqrt2\n");
            printf("names:  a = 2 ^ 100     then a * 3     ans is the previous result\n");
            printf("nums:   1.5e20   6.022e23   1e-6\n");
            printf("session: exact  approx  decimal  fraction  history  deg  rad  quit\n");
            printf("flags:   --prec N  --exact  --approx  --decimal  --fraction  --deg  --rad\n");
            printf("env:     CALC_APPROX=1   CALC_DECIMAL=1   CALC_DEG=1\n");
            printf("exact is the default; approx, --approx, or CALC_APPROX uses decimals\n");
            printf("decimal prints exact results as decimals; fraction restores n/d = decimal\n");
            printf("> ");
            free(line);
            continue;
        }
        if (line[0]) printf("%s\n", eval_expr(line));
        printf("> ");
        free(line);
    }
}

int main(int argc, char **argv) {
    const char *env = getenv("CALC_DEG");
    if (env && env[0] && env[0] != '0') use_degrees = 1;
    env = getenv("CALC_APPROX");
    if (env && env[0] && env[0] != '0') use_exact = 0;
    env = getenv("CALC_DECIMAL");
    if (env && env[0] && env[0] != '0') print_decimal = 1;
    { int argi = 1;
    while (argi < argc && argv[argi][0] == '-' && !isdigit((unsigned char)argv[argi][1])) {
        if (!strncmp(argv[argi], "--prec", 6)) {
            if (argv[argi][6] == '=') gprec = atoi(argv[argi] + 7);
            else if (argi + 1 < argc) gprec = atoi(argv[++argi]);
            if (gprec < 5) gprec = 5;
        } else if (!strcmp(argv[argi], "--deg")) use_degrees = 1;
        else if (!strcmp(argv[argi], "--rad")) use_degrees = 0;
        else if (!strcmp(argv[argi], "--exact")) use_exact = 1;
        else if (!strcmp(argv[argi], "--approx")) use_exact = 0;
        else if (!strcmp(argv[argi], "--decimal")) print_decimal = 1;
        else if (!strcmp(argv[argi], "--fraction")) print_decimal = 0;
        else break;
        argi++;
    }
    if (argi >= argc) { interactive(); return 0; }
    { size_t len = 0;
    { int i; for (i = argi; i < argc; i++) len += strlen(argv[i]) + 1;}
    { char *expr = malloc(len + 1);
    expr[0] = 0;
    { int i; for (i = argi; i < argc; i++) {
        if (i > argi) strcat(expr, " ");
        strcat(expr, argv[i]);
    }}
    printf("%s\n", eval_expr(expr));
    free(expr);
    return gerr ? 1 : 0;
} } } }
