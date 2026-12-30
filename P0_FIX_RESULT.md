# Euclid–Carmichael P0 backfill

**12,408,241 candidates checked, zero hits, zero unresolved** for the bounded
`n = 12` search. Lean's conclusion ends at the ten witnesses for `n = 2..11`.
The general existence question for `n = 12` is outside these results.

Local work on 2026-12-30 against `26cbb0771b87881be0b54dcba146563b49102d0e`.
The original Lean and C++ digests matched the audit inventory, and the
four-entry manifest passed before edits. Scope is the checkout named in
P0.3 and the Euclid–Carmichael finding at line 723 of `AUDIT_AND_PLAN.md`.
The older standalone programs in the parent directory were left untouched.

## Changes and evidence

| Audit issue | Local result |
| --- | --- |
| Proof boundary | Only the introductory comment changed in `EuclidCarmichael.lean`. `EuclidCarmichael.all_ec_n2_to_n11` proves ten specific `checkEC` equalities. Korselt's general criterion and the C++ sweep remain outside Lean. |
| Statement drift | The lock module checks the 17 public signatures and six checker definitions. The fresh modules matched 60 theorem records in the proof and six in the locks, including all generated helpers and exact transitive axiom sets. |
| Witness drift | Each of the ten C++ searches recovered the corresponding Lean witness. Python independently checked the prime prefixes, positive exponents, factors, products and Korselt divisibilities. Lean compared the reconstructed propositions before reduction. |
| Scope of enumeration | Default and explicit `12 100000000000000` gave identical stdout. Count, largest multiplier and sum agreed with independent enumeration over disjoint groups of primes. The former `10^8` bound covers only 152,482 candidates. |
| First-hit termination | The `11 30000` run found `k = 26624` and finished all 3,259 candidates. The maximum unsigned 64-bit limit at `n = 2` returned both hits and finished 1,344 candidates. |
| Inconclusive cases | A positive Pocklington certificate excludes primes. Every remaining survivor receives an exact divisor check. With `11 30000 --divisor-budget=0`, the actual witness was named on stderr, `unresolved=1`, status was incomplete and exit was 3. |
| Machine arithmetic | Strict decimal parsing precedes prime indexing. With `2 ≤ n ≤ 12`, even `P × (2^64 − 1) + 1 < 2^107`. The multiplier sum fits 128 bits. The out-of-width shift was removed, negation uses unsigned arithmetic and the high-bit operation guards zero. The self-test covers small and wide moduli. |

## Full run

The exact inclusive maximum is `742073813481000000000000001`, below `10^27`.
The C++ default run and the explicit run with undefined-behavior sanitization
both exited 0. The SHA-256 of each stdout stream was
`d9dc978e02d1a31319f9ac93579ef928565495bb5b057daa154ea339aa125dc8`.

```text
search n=12 primorial=7420738134810 k_limit=100000000000000 N_limit=742073813481000000000000001 self_test=ok
status=complete tested=12408241 max_k=100000000000000 sum_k=263249305212201016745 fermat_rejected=10984227 certified_prime=1423958 checked=56 found=0 unresolved=0
```

An additional run with `12 100000000000000 --divisor-budget=0` exited 3 and
identified the 56 fallback candidates. Its stderr SHA-256 was
`f9fd6e47fefd0dce2b9a2a04059132ed5fe1833d1a24c2f91bdc96039dce6d09`.
For those candidates an independent Python pass expanded every divisor of
`N - 1` as the Cartesian product of prime powers, including values above
`√N`. Across 24,855,424 divisors `d`, none satisfied both `d + 1 < N` and
`(d + 1) ∣ N`. This extra local check is separate from the regular gate.

## Local gate passed

`python3 -I -B ci/verify.py` exited 0. All ten manifest entries passed
before and after execution. The gate checked both modules, rejected 16
malformed invocations and matched 16 contracted runs, including the required
incomplete exit. The combined verifier log had SHA-256
`063d7ac0f994b50ed70454d2ad727a5230d775691cd3d828c301427183fdc7a9`.

In separate temporary copies, the gate rejected an omitted file, a stale
checksum, a changed axiom set, an added import and a change that counted
unresolved candidates as checked. Lean also rejected swapping the first
two witness types and changing the locked minimum factor count to two.

To reproduce from the checkout root, run

```sh
shasum -a 256 -c SHA256SUMS.txt
python3 -I -B ci/verify.py
```

Local tools were Lean 4.37.1 (`6be762c4573d467cf3159beda61a8e74cc269a36`),
Python 3.14.8 and Apple Clang 21.0.0 via `g++` on arm64 macOS.
The workflow parsed with push, pull request and manual triggers. The Ubuntu
24.04 / GCC 13 job and hosted toolchain installation were not run.
No push, pull request or remote change was made.
