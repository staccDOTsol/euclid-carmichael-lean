> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# euclid-carmichael-lean

Standalone, zero-import Lean `4.37.1` certification of all 10 Euclid-Carmichael
numbers for `n = 2..11` (`OEIS A393389`, `MO/509306`,
`google-deepmind/formal-conjectures#12829`), plus an exact 128-bit Montgomery
C++17 sweep for `n = 12`.

Author: `@staccoverflow`

## Certified Witnesses (`EuclidCarmichael.lean`)

A Euclid-Carmichael number for `n` is a Carmichael number `N = m + 1` whose
totient-shift `m = N - 1` has prime factors **exactly** the first `n` primes
`{2, 3, ..., p_n}` (every exponent `>= 1`).

`EuclidCarmichael.lean` (`317L`, `13,034B`, `0` imports, `0` errors,
`0` warnings, `0` `sorry`, `0` `native_decide`) proves soundness of trial-division
primality (`hasDivisorFrom_sound`, `isPrimeBool_sound`) and certifies every
witness via `checkEC`:
1. `qs.length >= 3`, strictly increasing, every `q in qs` passes `isPrimeBool`.
2. `listProd qs = N` (hence `N` is composite and squarefree).
3. Korselt's criterion: `(N - 1) % (q - 1) = 0` for every `q in qs`.
4. `powProd pes = N - 1` with primes exactly `[2, ..., p_n]` and all exponents `>= 1`.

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

All `17/17` exported theorems depend strictly on `[propext, Classical.choice, Quot.sound]`
or fewer (`9/17` depend on **zero** axioms).

## Honest Status of `n = 12` (`MO/509306` / `FC#12829`)

Existence of a Euclid-Carmichael number for `n = 12` (`p_12 = 37`,
`P_12# = 7420738134810`) remains **open**. Using `search_ec12_fast.cpp`
(128-bit Montgomery arithmetic, self-tested on `n = 11` in `0.01s`), we swept
all `37`-smooth `k <= 10^14` (`N <= 7.42 * 10^26`, `12,408,241` candidates)
with `0` hits (`psp23_comp = 0`), independently consistent with the `10^27`
search noted in `OEIS A393389`.

## Reproducing

```bash
# Lean 4.37.1 proof (zero Mathlib, zero Std)
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false EuclidCarmichael.lean

# Verify checksums
shasum -a 256 -c SHA256SUMS.txt

# C++17 sweep (self-test on n = 11, then n = 12 for k <= 10^14)
clang++ -O3 -std=c++17 search_ec12_fast.cpp -o search_ec12_fast
./search_ec12_fast 11 30000
./search_ec12_fast 12 100000000000000
```

## License

MIT License (c) 2026 `@staccoverflow`.
