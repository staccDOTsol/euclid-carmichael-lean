#include <algorithm>
#include <charconv>
#include <cstddef>
#include <cstdint>
#include <iostream>
#include <string>
#include <string_view>
#include <system_error>
#include <vector>

using u64 = std::uint64_t;
using u128 = unsigned __int128;

static constexpr u64 PRIMES[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
static constexpr unsigned PRIME_COUNT = sizeof(PRIMES) / sizeof(PRIMES[0]);
static constexpr u64 DEFAULT_LIMIT = 100000000000000ULL;

static constexpr u128 primorial(unsigned n) {
    u128 result = 1;
    for (unsigned i = 0; i < n; ++i) result *= PRIMES[i];
    return result;
}

static_assert(primorial(PRIME_COUNT) == 7420738134810ULL);
static_assert(primorial(PRIME_COUNT) * UINT64_MAX + 1 < (u128{1} << 107));

// All moduli here are odd, 7 <= N < 2^107. Doubling and the final carry fit.
struct Mont128 {
    u128 n;
    u128 r2;
    u64 n_inv; // -n^(-1) mod 2^64

    static u64 inv64(u64 a) {
        u64 x = a;
        for (int i = 0; i < 5; i++) x *= 2 - a * x;
        return x;
    }

    explicit Mont128(u128 mod) : n(mod) {
        n_inv = u64{0} - inv64((u64)mod);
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
        u128 s0 = (u128)(u64)lo + (u64)t0;
        u128 c = (s0 >> 64) + (t0 >> 64);
        u128 s1 = (u128)(u64)(lo >> 64) + (u64)t1 + c;
        u128 c1 = (s1 >> 64) + (t1 >> 64);
        u128 w1 = (u64)s1;
        u128 w2 = hi + c1; // hi < n, c1 <= 2^64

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

    static int top_bit(u128 exp) {
        if (!exp) return -1;
        if (exp >> 64) return 127 - __builtin_clzll((u64)(exp >> 64));
        return 63 - __builtin_clzll((u64)exp);
    }

    // Fast powmod(2, exp, n) using standard square-and-double.
    inline u128 pow2(u128 exp) const {
        u128 x = redc(r2, 0); // 1 in Montgomery domain
        for (int i = top_bit(exp); i >= 0; i--) {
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
        for (int i = top_bit(exp); i >= 0; i--) {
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

// Called only after the Fermat congruences for 2 and 3. Pocklington's
// criterion uses the known prime powers of m = N - 1. Each successful
// p forces the full p-part of m into q-1 for EVERY prime q dividing N.
// If their product exceeds sqrt(N), N cannot be composite. Failure to
// certify primality always goes to the exact certificate check below.
static bool certified_prime(const Mont128& M, unsigned n) {
    const u128 m = M.n - 1;
    u128 F = 1;
    for (unsigned i = n; i > 0; --i) {
        const u64 p = PRIMES[i - 1];
        if (gcd128(M.pow2(m / p) - 1, M.n) != 1 &&
            gcd128(M.pow_base(3, m / p) - 1, M.n) != 1) continue;
        for (u128 t = m; t % p == 0; t /= p) F *= p;
        if (F > M.n / F) return true;
    }
    return false;
}

static bool trial_prime(u64 q) {
    if (q % 2 == 0) return q == 2;
    for (u64 i = 3; i <= q / i; i += 2)
        if (q % i == 0) return false;
    return q >= 2;
}

// For a valid certificate, q-1 divides m and also N/q - 1, so q <= sqrt(N).
// Enumerate d | m with d <= sqrt(N), checking q = d+1 just once. Every d
// uses only the prime prefix. A depleted budget leaves this N unresolved.
struct Certificate {
    u128 N;
    u64 budget;
    std::vector<u64> qs;

    bool visit(unsigned i, u128 d) {
        if (i == 0) {
            if (!budget) return false;
            --budget;
            const u64 q = static_cast<u64>(d + 1); // < 2^55
            if (N % q == 0 && trial_prime(q)) qs.push_back(q);
            return true;
        }
        const u64 p = PRIMES[i - 1];
        for (u128 t = N - 1; d <= N / d; t /= p, d *= p) {
            if (!visit(i - 1, d)) return false;
            if (t % p != 0) break;
        }
        return true;
    }

    bool valid() {
        if (qs.size() < 3) return false;
        std::sort(qs.begin(), qs.end());
        u128 remaining = N;
        u64 prev = 1;
        for (u64 q : qs) {
            if (q <= prev || remaining % q || (N - 1) % (q - 1)) return false;
            remaining /= q;
            prev = q;
        }
        return remaining == 1;
    }
};

static std::string decimal(u128 x) {
    std::string result;
    do {
        result.push_back('0' + x % 10);
        x /= 10;
    } while (x);
    std::reverse(result.begin(), result.end());
    return result;
}

struct Sweep {
    unsigned n;
    u64 limit, budget;
    u128 P;
    u64 tested = 0, largest = 0, fermat_rejected = 0, primes = 0;
    u64 checked = 0, found = 0, unresolved = 0;
    u128 sum = 0;

    void test(u64 k) {
        ++tested;
        largest = std::max(largest, k);
        sum += k;
        const u128 m = P * k;
        const u128 N = m + 1;
        Mont128 M(N);
        // 2 and 3 divide m, hence are units modulo N.
        if (M.pow2(m) != 1 || M.pow_base(3, m) != 1) {
            ++fermat_rejected;
            return;
        }
        if (certified_prime(M, n)) {
            ++primes;
            return;
        }
        Certificate cert{N, budget, {}};
        if (!cert.visit(n, 1)) {
            ++unresolved;
            std::cerr << "unresolved n=" << n << " k=" << k << " N=" << decimal(N)
                      << " divisor_budget=" << budget << "\n";
            return;
        }
        ++checked;
        if (!cert.valid()) return;
        ++found;
        std::cout << "hit n=" << n << " k=" << k << " N=" << decimal(N) << " factors=";
        for (std::size_t i = 0; i < cert.qs.size(); ++i)
            std::cout << (i ? "*" : "") << cert.qs[i];
        std::cout << "\n";
    }

    void dfs(unsigned i, u64 k) {
        if (i == n) {
            test(k);
            return;
        }
        const u64 p = PRIMES[i];
        for (;;) {
            dfs(i + 1, k);
            if (k > limit / p) break;
            k *= p;
        }
    }

    int run() {
        std::cout << "search n=" << n << " primorial=" << decimal(P) << " k_limit=" << limit
                  << " N_limit=" << decimal(P * limit + 1) << " self_test=ok\n" << std::flush;
        dfs(0, 1);
        const bool complete = tested && !unresolved && tested == fermat_rejected + primes + checked;
        std::cout << "status=" << (complete ? "complete" : "incomplete")
                  << " tested=" << tested << " max_k=" << largest << " sum_k=" << decimal(sum)
                  << " fermat_rejected=" << fermat_rejected << " certified_prime=" << primes
                  << " checked=" << checked << " found=" << found << " unresolved=" << unresolved
                  << "\n" << std::flush;
        return complete && std::cout && std::cerr ? 0 : 3;
    }
};

static bool self_test() {
    const u128 m11 = 5339722489221120ULL;
    const Mont128 small(m11 + 1);
    // k = 2^63. Reference residues from integer pow(base, m, m+1).
    const u128 m = primorial(12) << 63;
    const Mont128 large(m + 1);
    return small.pow2(m11) == 1 && small.pow_base(3, m11) == 1 &&
           large.pow2(m) == ((u128{3250901127621} << 64) | 16925571623193083630ULL) &&
           large.pow_base(3, m) == ((u128{3662017481696} << 64) | 17888163648664514404ULL);
}

static bool parse(std::string_view text, u64& out) {
    const auto end = text.data() + text.size();
    const auto result = std::from_chars(text.data(), end, out);
    return result.ec == std::errc{} && result.ptr == end;
}

int main(int argc, char** argv) {
    u64 n = PRIME_COUNT, limit = DEFAULT_LIMIT, budget = UINT64_MAX;
    constexpr std::string_view option = "--divisor-budget=";
    if (argc > 4 || (argc > 1 && !parse(argv[1], n)) || n < 2 || n > PRIME_COUNT ||
        (argc > 2 && !parse(argv[2], limit)) || !limit ||
        (argc == 4 && (std::string_view(argv[3]).substr(0, option.size()) != option ||
                       !parse(std::string_view(argv[3]).substr(option.size()), budget)))) {
        std::cerr << "usage: search_ec12_fast [n=2..12 [positive_max_k [--divisor-budget=uint64]]]\n";
        return 2;
    }
    if (!self_test()) {
        std::cerr << "Mont128 self-test failed\n";
        return 1;
    }
    const auto count = static_cast<unsigned>(n);
    return Sweep{count, limit, budget, primorial(count)}.run();
}
