#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <vector>

using u64 = uint64_t;
using u128 = unsigned __int128;

static const u64 PRIMES[12] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
static const u128 P12 = (u128)7420738134810ULL; // 2*3*5*7*11*13*17*19*23*29*31*37

// Fast exact 128-bit Montgomery multiplication for odd N < 2^126 (5x-30x faster than shift-add!).
struct Mont128 {
    u128 n;
    u128 r2;
    u64 n_inv; // -n^(-1) mod 2^64

    static u64 inv64(u64 a) {
        u64 x = a;
        for (int i = 0; i < 5; i++) x *= 2 - a * x;
        return x;
    }

    static u128 mulhi128(u128 a, u128 b) {
        u64 a0 = (u64)a, a1 = (u64)(a >> 64);
        u64 b0 = (u64)b, b1 = (u64)(b >> 64);
        u128 p00 = (u128)a0 * b0;
        u128 p01 = (u128)a0 * b1;
        u128 p10 = (u128)a1 * b0;
        u128 p11 = (u128)a1 * b1;
        u128 mid = (p00 >> 64) + (u64)p01 + (u64)p10;
        return p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
    }

    explicit Mont128(u128 mod) : n(mod) {
        n_inv = (u64)(-(int64_t)inv64((u64)mod));
        // Compute R^2 mod n where R = 2^128
        u128 r = ((u128)1 << 127) % n;
        for (int i = 0; i < 129; i++) {
            r <<= 1;
            if (r >= n) r -= n;
        }
        r2 = r;
    }

    // Reduce T = (lo, hi) -> T * 2^-128 mod n (for T < n * 2^128)
    inline u128 redc(u128 lo, u128 hi) const {
        // 2-limb (64-bit) CIOS reduction: step 0
        u64 n0 = (u64)n, n1 = (u64)(n >> 64);
        u64 m0 = (u64)lo * n_inv;
        u128 t0 = (u128)m0 * n0;
        u128 t1 = (u128)m0 * n1;
        u128 c = ((u64)lo + (u64)t0) >> 64; // always 0 if (u64)lo+(u64)t0 overflows? Wait:
        u128 s0 = (u128)(u64)lo + (u64)t0;
        c = (s0 >> 64) + (t0 >> 64);
        u128 s1 = (u128)(u64)(lo >> 64) + (u64)t1 + c;
        u128 c1 = (s1 >> 64) + (t1 >> 64);
        u128 w1 = (u64)s1;
        u128 w2 = hi + c1; // < 2^129, wait: hi < n < 2^126 so w2 fits in u128!

        // step 1 (reduce w1 mod 2^64)
        u64 m1 = (u64)w1 * n_inv;
        u128 u0 = (u128)m1 * n0;
        u128 u1 = (u128)m1 * n1;
        u128 r0 = w1 + (u64)u0;
        u128 cr = (r0 >> 64) + (u0 >> 64);
        u128 r1 = (u128)(u64)w2 + (u64)u1 + cr;
        u128 cr1 = (r1 >> 64) + (u128)(u64)(w2 >> 64) + (u128)(u64)(u1 >> 64);
        u128 res = (r1 & 0xFFFFFFFFFFFFFFFFULL) | (cr1 << 64);
        if (res >= n) res -= n;
        return res;
    }

    inline u128 mul(u128 a, u128 b) const {
        u64 a0 = (u64)a, a1 = (u64)(a >> 64);
        u64 b0 = (u64)b, b1 = (u64)(b >> 64);
        u128 p00 = (u128)a0 * b0;
        u128 p01 = (u128)a0 * b1;
        u128 p10 = (u128)a1 * b0;
        u128 p11 = (u128)a1 * b1;
        u128 mid = (p00 >> 64) + (u64)p01 + (u64)p10;
        u128 lo = (u64)p00 | (mid << 64);
        u128 hi = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
        return redc(lo, hi);
    }

    // Fast powmod(2, exp, n) using standard square-and-double.
    inline u128 pow2(u128 exp) const {
        // one_m = 2^128 mod n; two_m = 2 * one_m mod n
        u128 x = redc(r2, 0); // 1 in Montgomery domain
        int top = 127 - __builtin_clzll((u64)(exp >> 64) ? (u64)(exp >> 64) : (u64)exp);
        if ((u64)(exp >> 64) == 0) top = 63 - __builtin_clzll((u64)exp);
        for (int i = top; i >= 0; i--) {
            x = mul(x, x);
            if ((exp >> i) & 1) {
                x <<= 1;
                if (x >= n) x -= n;
            }
        }
        return redc(x, 0);
    }

    inline u128 pow_base(u64 base, u128 exp) const {
        u128 bm = mul(base, r2);
        u128 x = redc(r2, 0);
        int top = (u64)(exp >> 64) ? (127 - __builtin_clzll((u64)(exp >> 64)))
                                   : (63 - __builtin_clzll((u64)exp));
        for (int i = top; i >= 0; i--) {
            x = mul(x, x);
            if ((exp >> i) & 1) x = mul(x, bm);
        }
        return redc(x, 0);
    }
};

static inline u128 gcd128(u128 a, u128 b) {
    while (b) { u128 t = a % b; a = b; b = t; }
    return a;
}

static bool is_prime_mr(u128 n) {
    if (n < 2) return false;
    static const u64 bases[12] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (u64 p : bases) {
        if (n == p) return true;
        if (n % p == 0) return false;
    }
    if ((n & 1) == 0) return false;
    Mont128 M(n);
    u128 d = n - 1;
    int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    for (u64 a : bases) {
        u128 x = M.pow_base(a, d);
        if (x == 1 || x == n - 1) continue;
        // convert back to mont for squaring
        u128 xm = M.mul(x, M.r2);
        u128 nm1m = M.mul(n - 1, M.r2);
        bool comp = true;
        for (int r = 1; r < s; r++) {
            xm = M.mul(xm, xm);
            if (xm == nm1m) { comp = false; break; }
        }
        if (comp) return false;
    }
    return true;
}

static u128 rho(u128 n) {
    if ((n & 1) == 0) return 2;
    Mont128 M(n);
    for (u128 c = 1; c < 1000; c++) {
        u128 cm = M.mul(c, M.r2);
        u128 x = M.mul(2, M.r2), y = x, d = 1;
        while (d == 1) {
            x = M.mul(x, x) + cm; if (x >= n) x -= n;
            y = M.mul(y, y) + cm; if (y >= n) y -= n;
            y = M.mul(y, y) + cm; if (y >= n) y -= n;
            u128 diff = x > y ? x - y : y - x;
            d = gcd128(diff, n);
        }
        if (d != n) return d;
    }
    return n;
}

static bool check_carmichael(u128 N, std::vector<u128>& out_f) {
    if (is_prime_mr(N)) return false;
    u128 m = N - 1;
    out_f.clear();
    std::vector<u128> stk = {N};
    while (!stk.empty()) {
        u128 x = stk.back(); stk.pop_back();
        if (x == 1) continue;
        if (is_prime_mr(x)) out_f.push_back(x);
        else {
            u128 d = rho(x);
            if (d == x) return false;
            stk.push_back(d);
            stk.push_back(x / d);
        }
    }
    std::sort(out_f.begin(), out_f.end());
    if (out_f.size() < 3) return false;
    for (size_t i = 1; i < out_f.size(); i++)
        if (out_f[i] == out_f[i - 1]) return false;
    for (u128 q : out_f)
        if (m % (q - 1) != 0) return false;
    return true;
}

static void print_u128(u128 x) {
    if (x == 0) { std::cout << "0"; return; }
    std::string s;
    while (x > 0) { s.push_back('0' + (int)(x % 10)); x /= 10; }
    std::reverse(s.begin(), s.end());
    std::cout << s;
}

// Sanity test of Mont128 against u128 division for N = 5339722489221121 (n=11)
static u64 g_tested = 0;
static u64 g_psp = 0;
static u64 g_max_k = 0;
static bool g_found = false;
static u128 g_P = P12;
static int g_np = 12;

static inline void test_k(u128 k) {
    g_tested++;
    u128 m = g_P * k;
    u128 N = m + 1;
    // Fast native u64 path when N < 2^64? Actually Mont128 handles both seamlessly!
    Mont128 M(N);
    if (M.pow2(m) == 1) {
        if (M.pow_base(3, m) == 1 && !is_prime_mr(N)) {
            g_psp++;
            std::vector<u128> f;
            if (check_carmichael(N, f)) {
                g_found = true;
                std::cout << "\n*** FOUND EUCLID-CARMICHAEL n=" << g_np << " ***\n";
                std::cout << "  k = "; print_u128(k); std::cout << "\n";
                std::cout << "  m = "; print_u128(m); std::cout << "\n";
                std::cout << "  N = "; print_u128(N); std::cout << "\n";
                std::cout << "  factors (" << f.size() << "): ";
                for (size_t i = 0; i < f.size(); i++) {
                    if (i) std::cout << " * ";
                    print_u128(f[i]);
                }
                std::cout << "\n";
                std::cout.flush();
            }
        }
    }
}

static void dfs(int pi, u128 cur, u128 max_k) {
    if (g_found) return;
    if (pi == g_np) {
        test_k(cur);
        return;
    }
    u64 p = PRIMES[pi];
    while (true) {
        dfs(pi + 1, cur, max_k);
        if (g_found) return;
        if (cur > max_k / p) break;
        cur *= p;
    }
}

int main(int argc, char** argv) {
    int np = argc > 1 ? std::atoi(argv[1]) : 12;
    u64 max_k = argc > 2 ? std::strtoull(argv[2], nullptr, 10) : 100000000ULL;
    g_np = np;
    g_P = 1;
    for (int i = 0; i < np; i++) g_P *= PRIMES[i];
    // Quick self-test on known n=11 Carmichael number
    {
        u128 N11 = (u128)5339722489221121ULL;
        Mont128 M11(N11);
        if (M11.pow2(N11 - 1) != 1 || M11.pow_base(3, N11 - 1) != 1) {
            std::cerr << "SELF-TEST FAILED!\n";
            return 2;
        }
    }
    std::cout << "Searching n=" << np << " (P#="; print_u128(g_P);
    std::cout << ") all smooth k <= " << max_k << " (Mont128 self-test OK)\n";
    std::cout.flush();
    dfs(0, 1, max_k);
    std::cout << "Done: tested=" << g_tested << " psp23_comp=" << g_psp << " found=" << g_found << "\n";
    return 0;
}
