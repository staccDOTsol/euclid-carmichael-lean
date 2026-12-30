> Support independent math & formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# euclid-carmichael-lean

**Lean certifies ten witnesses, one for each `n = 2..11`.** A separate C++17
search found no witness for `n = 12` among 12,408,241 candidates with
`1 ≤ k ≤ 10^14`. Existence beyond this range remains undecided here.

Author @staccoverflow · OEIS A393389 · MO/509306 · google-deepmind/formal-conjectures#12829

## Verify locally

Run from a clean checkout with Lean 4.37.1 (see `lean-toolchain`), Python 3,
`shasum` and GCC or Clang with 128-bit integer and UBSan support.

```sh
python3 -I -B ci/verify.py
```

The gate checks the manifest before and after execution. It compiles both Lean
modules in a fresh directory, checks exact theorem dependencies against
[`ci/contract.json`](ci/contract.json), runs the full default sweep and compares
both output streams and exit codes. It reconstructs the ten certificates from
the executable's output and compares their unreduced propositions to the
compiled Lean declarations. [Local verification record](P0_FIX_RESULT.md).

## What Lean checks

For the first `n` primes, write `P` for their product. A Euclid-Carmichael
witness has `N = P k + 1`, where `k ≥ 1` has no prime divisor outside this
prefix, and `N` is a Carmichael number. In the zero-import module
[`EuclidCarmichael.lean`](EuclidCarmichael.lean),
`EuclidCarmichael.all_ec_n2_to_n11` is a conjunction of ten concrete
`checkEC ps N qs pes = true` propositions with no hypotheses.

* `qs` lists at least three strictly increasing primes with product `N`.
  `isPrimeBool_sound` proves the trial-division primality test sound.
* Each `q` in `qs` satisfies `(q - 1) ∣ (N - 1)`.
* The bases in `pes` equal `ps` in order, all exponents are positive, and
  the prime powers multiply to `N - 1`.

The mathematical interpretation uses Korselt's criterion outside Lean.
The gate independently enumerates the prime prefixes. The certificates give
existence without a minimality or uniqueness claim.

| `n` | `p_n` | `N` | Prime Factors of `N` | Axioms |
| ---: | ---: | --- | --- | --- |
| 2 | 3 | `1729` | `7 * 13 * 19` | `0` axioms |
| 3 | 5 | `19683001` | `13 * 37 * 151 * 271` | `0` axioms |
| 4 | 7 | `432081216001` | `271 * 433 * 487 * 7561` | `0` axioms |
| 5 | 11 | `5031181` | `19 * 23 * 29 * 397` | `0` axioms |
| 6 | 13 | `7207201` | `17 * 353 * 1201` | `0` axioms |
| 7 | 17 | `9434224801` | `23 * 241 * 1021 * 1667` | `0` axioms |
| 8 | 19 | `410781871501` | `61 * 571 * 1021 * 11551` | `0` axioms |
| 9 | 23 | `43190779632001` | `31 * 41 * 79 * 251 * 599 * 2861` | `0` axioms |
| 10 | 29 | `60453613919808869761` | `47 * 61 * 79 * 331 * 2731 * 7177 * 41141` | std-3 |
| 11 | 31 | `5339722489221121` | `191 * 349 * 859 * 5153 * 18097` | std-3 |

Of the 17 public theorems, nine use no axioms. The other eight use exactly
`propext`, `Classical.choice` and `Quot.sound` (std-3). The separate
[`ci/StatementLocks.lean`](ci/StatementLocks.lean) checks those signatures
and the defining equations of the six checker functions.

## Bounded C++ search for n = 12

For `P = 7420738134810`, the inclusive maximum is
`N = 7420738134810 × 10^14 + 1 = 742073813481000000000000001`.
This is below `10^27`. The sweep is computational evidence only.

| Inclusive k limit | Tested | Fermat rejects | Certified prime | Exact fallback | Hits | Unresolved |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 10^8 | 152,482 | 130,262 | 22,220 | 0 | 0 | 0 |
| 10^14 (default) | 12,408,241 | 10,984,227 | 1,423,958 | 56 | 0 | 0 |

To run the companion alone, build outside the checkout.

```sh
build=$(mktemp -d)
g++ -O2 -std=c++17 -Wall -Wextra -Werror -fsanitize=undefined -fno-sanitize-recover=all \
  search_ec12_fast.cpp -o "$build/search_ec12_fast"
"$build/search_ec12_fast" 11 30000
"$build/search_ec12_fast" 12 100000000000000
```

With no arguments the executable runs the second sweep. It accepts a decimal
`n` from 2 through 12 and a positive unsigned 64-bit inclusive limit. The optional
third argument `--divisor-budget=B` limits fallback divisor checks per candidate.
Budget exhaustion reports each unresolved `n, k, N` on stderr, marks the run
`incomplete` and returns 3. Malformed arguments return 2 and self-test failure
returns 1. Only exit 0 with `status=complete` and `unresolved=0` establishes
completion. A timeout or missing summary leaves the result incomplete.

### Why the range and filters suffice

1. The recursion starts at 1 and increments each prefix-prime exponent from
   zero until another multiplication would exceed the limit. Unique
   factorization gives one visit per smooth `k`. The search continues after
   hits. Python independently splits the primes into two groups and checks
   the count, maximum and sum of admissible products.
2. Put `m = N - 1`. Bases 2 and 3 divide `m` and are units modulo `N`.
   A failed Fermat congruence for either base rules out a Carmichael number.
3. For survivors, Pocklington's criterion can certify primality. For a prime
   `p ∣ m`, if either base `a` has `gcd(a^(m/p) - 1, N) = 1`, its order modulo
   every prime `q ∣ N` divides `m` but cannot divide `m/p`. Thus the entire
   power of `p` in `m` divides `q - 1`. When the product of those powers
   exceeds `√N`, every prime divisor exceeds `√N`, forcing primality.
4. All remaining candidates go to the exact check. For any valid factor
   `q`, Korselt gives `N/q ≡ 1 mod (q - 1)`. Since `N/q > 1`, it is at least
   `q`. Hence `q ≤ √N`. Enumerating all divisors `d ∣ m` up to `√N` includes
   every required `d = q - 1`. The fallback tests `d + 1` for divisibility
   and primality by trial division, then checks the sorted distinct factors,
   their full product and all Korselt divisibilities.

## License

MIT License (c) 2026 @staccoverflow.
