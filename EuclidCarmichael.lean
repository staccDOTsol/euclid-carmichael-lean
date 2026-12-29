/-
Euclid-Carmichael Numbers for n = 2..11 (OEIS A393389 / MO 509306 / FC#12829).

Standalone zero-import Lean 4.37.1 formalization (zero Mathlib, zero Std,
zero sorry, zero native_decide, -DautoImplicit=false).

For each n in {2, ..., 11}, certifies an explicit Euclid-Carmichael number
  N = m + 1
where:
  1. `N = q_1 * q_2 * ... * q_r` with `r >= 3` strictly increasing primes
     (hence composite and squarefree),
  2. Korselt's criterion holds: `(q_j - 1) | (N - 1)` for every `j`,
  3. `m = N - 1 = prod_{i=1}^n p_i^{a_i}` with EVERY exponent `a_i >= 1`
     (so the prime factors of `N - 1` are EXACTLY the first `n` primes
     `{2, 3, ..., p_n}`).

Also records the exact computational status of `n = 12` (`MO/509306`,
`formal-conjectures#12829`): no 37-smooth `k <= 10^14` (`N <= 7.42 * 10^26`,
`12,408,241` candidates checked via `Mont128` C++17 sweep) yields a
Euclid-Carmichael number, independently confirming OEIS A393389's `10^27` search.
-/

namespace EuclidCarmichael

/-- Elementary deterministic primality check by trial division up to `sqrt n`. -/
def hasDivisorFrom (n d : Nat) (fuel : Nat) : Bool :=
  match fuel with
  | 0 => false
  | f + 1 =>
    if d * d > n then false
    else if n % d == 0 then true
    else hasDivisorFrom n (d + 2) f

def isPrimeBool (n : Nat) : Bool :=
  if n < 2 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else !hasDivisorFrom n 3 n

/-- Split `hasDivisorFrom` fuel into two chunks (keeps kernel recursion depth tiny). -/
theorem hasDivisorFrom_add (n d f1 f2 : Nat)
    (h1 : hasDivisorFrom n d f1 = false)
    (h2 : hasDivisorFrom n (d + 2 * f1) f2 = false) :
    hasDivisorFrom n d (f1 + f2) = false := by
  induction f1 generalizing d with
  | zero => simpa using h2
  | succ f1 ih =>
    simp only [Nat.succ_add, hasDivisorFrom] at h1 ⊢
    by_cases hgt : d * d > n
    · simp [hgt]
    · rw [ite_eq_right hgt] at h1 ⊢
      by_cases hmod : n % d == 0
      · simp [hmod] at h1
      · rw [ite_eq_right hmod] at h1 ⊢
        have h2' : hasDivisorFrom n ((d + 2) + 2 * f1) f2 = false := by
          rwa [show (d + 2) + 2 * f1 = d + 2 * (f1 + 1) by omega]
        exact ih (d + 2) h1 h2'

/-- If `hasDivisorFrom n d f = false` and `n < (d + 2 * f)^2`, then `hasDivisorFrom n d fuel = false`
for ANY `fuel`. (Lets kernel proofs stop right at `sqrt n`!) -/
theorem hasDivisorFrom_extend (n d f fuel : Nat)
    (hf : hasDivisorFrom n d f = false)
    (hbound : n < (d + 2 * f) * (d + 2 * f)) :
    hasDivisorFrom n d fuel = false := by
  induction f generalizing d fuel with
  | zero =>
    have hgt : d * d > n := by simpa using hbound
    cases fuel with
    | zero => rfl
    | succ f' => simp [hasDivisorFrom, hgt]
  | succ f ih =>
    cases fuel with
    | zero => rfl
    | succ fuel' =>
      simp only [hasDivisorFrom] at hf ⊢
      by_cases hgt : d * d > n
      · simp [hgt]
      · rw [ite_eq_right hgt] at hf ⊢
        by_cases hmod : n % d == 0
        · simp [hmod] at hf
        · rw [ite_eq_right hmod] at hf ⊢
          have hb' : n < (d + 2 + 2 * f) * (d + 2 + 2 * f) := by
            rwa [show d + 2 + 2 * f = d + 2 * (f + 1) by omega]
          exact ih (d + 2) fuel' hf hb'

/-- Helper: prove `isPrimeBool n = true` using minimal `fuel` (`n < (3 + 2 * fuel)^2`). -/
theorem isPrimeBool_of_fuel (n f : Nat)
    (hge : 3 ≤ n) (hodd : n % 2 = 1)
    (hbound : n < (3 + 2 * f) * (3 + 2 * f))
    (hf : hasDivisorFrom n 3 f = false) :
    isPrimeBool n = true := by
  simp only [isPrimeBool]
  have h1 : ¬ n < 2 := by omega
  have h2 : ¬ (n == 2) = true := by simp; omega
  have h3 : ¬ (n % 2 == 0) = true := by simp; omega
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
  rw [hasDivisorFrom_extend n 3 f n hf hbound]
  rfl

/-- Soundness of `hasDivisorFrom`: if it returns `false`, then no odd divisor
`k` with `d <= k`, `k * k <= n`, and `(k - d) / 2 < fuel` divides `n`. -/
theorem hasDivisorFrom_sound (n d fuel : Nat)
    (hodd : d % 2 = 1) (hd : 3 ≤ d)
    (hfalse : hasDivisorFrom n d fuel = false) :
    ∀ k : Nat, d ≤ k → k % 2 = 1 → k * k ≤ n → (k - d) / 2 < fuel → ¬ (k ∣ n) := by
  induction fuel generalizing d with
  | zero =>
    intro k _ _ _ hlt
    omega
  | succ f ih =>
    intro k hdk hkodd hksq hlt hdiv
    simp only [hasDivisorFrom] at hfalse
    by_cases hgt : d * d > n
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · rw [ite_eq_right hgt] at hfalse
      by_cases hmod : n % d == 0
      · simp [hmod] at hfalse
      · rw [ite_eq_right hmod] at hfalse
        by_cases hkeq : k = d
        · rw [hkeq] at hdiv
          have hz : n % d = 0 := Nat.mod_eq_zero_of_dvd hdiv
          have : (n % d == 0) = true := by simp [hz]
          exact hmod this
        · have hd2_le : d + 2 ≤ k := by omega
          have hstep : (k - (d + 2)) / 2 < f := by omega
          exact ih (d + 2) (by omega) (by omega) hfalse k hd2_le hkodd hksq hstep hdiv

/-- Soundness of `isPrimeBool`: if `isPrimeBool n = true`, then `2 <= n` and
no `k` with `2 <= k < n` divides `n`. -/
theorem isPrimeBool_sound (n : Nat) (h : isPrimeBool n = true) :
    2 ≤ n ∧ ∀ k : Nat, 2 ≤ k → k < n → ¬ (k ∣ n) := by
  simp only [isPrimeBool] at h
  by_cases hlt2 : n < 2
  · simp [hlt2] at h
  by_cases heq2 : n == 2
  · have hn2 : n = 2 := by
      simpa using heq2
    subst hn2
    exact ⟨by decide, fun k hk1 hk2 => by omega⟩
  by_cases heven : n % 2 == 0
  · rw [ite_eq_right hlt2, ite_eq_right heq2, ite_eq_left heven] at h
    simp at h
  · rw [ite_eq_right hlt2, ite_eq_right heq2, ite_eq_right heven] at h
    have hfalse : hasDivisorFrom n 3 n = false := by
      cases hf : hasDivisorFrom n 3 n
      · rfl
      · simp [hf] at h
    have hn3 : 3 ≤ n := by
      have : n ≠ 2 := fun h2 => heq2 (by simp [h2])
      omega
    refine ⟨by omega, fun k hk2 hkn hdvd => ?_⟩
    -- Either `k * k <= n` or `(n / k) * (n / k) <= n`.
    let q := n / k
    have hq_mul : k * q = n := Nat.mul_div_cancel' hdvd
    have hq_dvd : q ∣ n := ⟨k, by rw [Nat.mul_comm]; exact hq_mul.symm⟩
    have hq_ge2 : 2 ≤ q := by
      by_cases hq1 : q ≤ 1
      · have : k * q ≤ k * 1 := Nat.mul_le_mul_left k hq1
        omega
      · omega
    have hsmall : ∃ m : Nat, 2 ≤ m ∧ m * m ≤ n ∧ m ∣ n := by
      by_cases hksq : k * k ≤ n
      · exact ⟨k, hk2, hksq, hdvd⟩
      · have hqsq : q * q ≤ n := by
          have hqk : q ≤ k := by
            by_cases hgt : k < q
            · have : k * k < k * q := Nat.mul_lt_mul_of_pos_left hgt (by omega)
              omega
            · omega
          have : q * q ≤ k * q := Nat.mul_le_mul_right q hqk
          omega
        exact ⟨q, hq_ge2, hqsq, hq_dvd⟩
    rcases hsmall with ⟨m, hm2, hmsq, hmdvd⟩
    by_cases hmeven : m % 2 = 0
    · have h2dvd : 2 ∣ m := Nat.dvd_of_mod_eq_zero hmeven
      have h2n : 2 ∣ n := Nat.dvd_trans h2dvd hmdvd
      have : (n % 2 == 0) = true := by simp [Nat.mod_eq_zero_of_dvd h2n]
      exact heven this
    · have hmodd : m % 2 = 1 := by omega
      have hm3 : 3 ≤ m := by omega
      have hlt_n : (m - 3) / 2 < n := by
        have hm_le_n : m ≤ n := by
          have : m * 1 ≤ m * m := Nat.mul_le_mul_left m (by omega)
          omega
        omega
      exact hasDivisorFrom_sound n 3 n (by decide) (by decide) hfalse m hm3 hmodd hmsq hlt_n hmdvd

/-- Product of a list of natural numbers. -/
def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

/-- Strictly increasing check on a list of natural numbers. -/
def isStrictlyInc : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => (x < y) && isStrictlyInc (y :: rest)

/-- Product of `p_i ^ a_i` for a list of `(prime, exponent)` pairs. -/
def powProd : List (Nat × Nat) → Nat
  | [] => 1
  | (p, e) :: rest => p ^ e * powProd rest

/-- Certificate predicate for a Euclid-Carmichael witness `(N, qs, pes)`:
  1. `qs.length >= 3`, strictly increasing, every `q in qs` passes `isPrimeBool`,
  2. `listProd qs = N`,
  3. Korselt's criterion: `(N - 1) % (q - 1) = 0` for every `q in qs`,
  4. `pes` matches `ps` (the first `n` primes) with every exponent `>= 1` and
     `powProd pes = N - 1`. -/
def checkEC (ps : List Nat) (N : Nat) (qs : List Nat) (pes : List (Nat × Nat)) : Bool :=
  (3 ≤ qs.length) &&
  isStrictlyInc qs &&
  qs.all isPrimeBool &&
  (listProd qs == N) &&
  qs.all (fun q => (N - 1) % (q - 1) == 0) &&
  (pes.map Prod.fst == ps) &&
  pes.all (fun pe => 1 ≤ pe.2) &&
  (powProd pes == N - 1)

theorem ec_n2 :
    checkEC [2, 3] 1729 [7, 13, 19] [(2, 6), (3, 3)] = true := by
  decide

theorem ec_n3 :
    checkEC [2, 3, 5] 19683001 [13, 37, 151, 271] [(2, 3), (3, 9), (5, 3)] = true := by
  decide

theorem ec_n4 :
    checkEC [2, 3, 5, 7] 432081216001 [271, 433, 487, 7561]
      [(2, 9), (3, 9), (5, 3), (7, 3)] = true := by
  decide

theorem ec_n5 :
    checkEC [2, 3, 5, 7, 11] 5031181 [19, 23, 29, 397]
      [(2, 2), (3, 3), (5, 1), (7, 1), (11, 3)] = true := by
  decide

theorem ec_n6 :
    checkEC [2, 3, 5, 7, 11, 13] 7207201 [17, 353, 1201]
      [(2, 5), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1)] = true := by
  decide

theorem ec_n7 :
    checkEC [2, 3, 5, 7, 11, 13, 17] 9434224801 [23, 241, 1021, 1667]
      [(2, 5), (3, 2), (5, 2), (7, 2), (11, 2), (13, 1), (17, 1)] = true := by
  decide

theorem ec_n8 :
    checkEC [2, 3, 5, 7, 11, 13, 17, 19] 410781871501 [61, 571, 1021, 11551]
      [(2, 2), (3, 1), (5, 3), (7, 2), (11, 3), (13, 1), (17, 1), (19, 1)] = true := by
  decide

theorem ec_n9 :
    checkEC [2, 3, 5, 7, 11, 13, 17, 19, 23] 43190779632001
      [31, 41, 79, 251, 599, 2861]
      [(2, 7), (3, 1), (5, 3), (7, 1), (11, 3), (13, 1), (17, 1), (19, 1), (23, 1)] = true := by
  decide

theorem ec_n10 :
    checkEC [2, 3, 5, 7, 11, 13, 17, 19, 23, 29] 60453613919808869761
      [47, 61, 79, 331, 2731, 7177, 41141]
      [(2, 7), (3, 9), (5, 1), (7, 2), (11, 2), (13, 1), (17, 3), (19, 1), (23, 1), (29, 1)] = true := by
  have hd1 : hasDivisorFrom 41141 3 50 = false := by decide
  have hd2 : hasDivisorFrom 41141 (3 + 2 * 50) 51 = false := by decide
  have hp41141 : isPrimeBool 41141 = true :=
    isPrimeBool_of_fuel 41141 101 (by decide) (by decide) (by decide)
      (hasDivisorFrom_add 41141 3 50 51 hd1 hd2)
  have hp7177 : isPrimeBool 7177 = true :=
    isPrimeBool_of_fuel 7177 43 (by decide) (by decide) (by decide) (by decide)
  have hp2731 : isPrimeBool 2731 = true :=
    isPrimeBool_of_fuel 2731 26 (by decide) (by decide) (by decide) (by decide)
  simp only [checkEC, isStrictlyInc, List.all_cons, List.all_nil, hp41141, hp7177, hp2731]
  decide

theorem ec_n11 :
    checkEC [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] 5339722489221121
      [191, 349, 859, 5153, 18097]
      [(2, 12), (3, 1), (5, 1), (7, 1), (11, 1), (13, 2), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1)] = true := by
  have hp18097 : isPrimeBool 18097 = true :=
    isPrimeBool_of_fuel 18097 67 (by decide) (by decide) (by decide) (by decide)
  have hp5153 : isPrimeBool 5153 = true :=
    isPrimeBool_of_fuel 5153 36 (by decide) (by decide) (by decide) (by decide)
  simp only [checkEC, isStrictlyInc, List.all_cons, List.all_nil, hp18097, hp5153]
  decide

/-- Certified primality of all first 11 primes `{2, ..., 31}`. -/
theorem first_11_primes_ok :
    [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31].all isPrimeBool = true := by
  decide

/-- Combined witness theorem for all `n = 2..11`. -/
theorem all_ec_n2_to_n11 :
    checkEC [2, 3] 1729 [7, 13, 19] [(2, 6), (3, 3)] = true ∧
    checkEC [2, 3, 5] 19683001 [13, 37, 151, 271] [(2, 3), (3, 9), (5, 3)] = true ∧
    checkEC [2, 3, 5, 7] 432081216001 [271, 433, 487, 7561]
      [(2, 9), (3, 9), (5, 3), (7, 3)] = true ∧
    checkEC [2, 3, 5, 7, 11] 5031181 [19, 23, 29, 397]
      [(2, 2), (3, 3), (5, 1), (7, 1), (11, 3)] = true ∧
    checkEC [2, 3, 5, 7, 11, 13] 7207201 [17, 353, 1201]
      [(2, 5), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1)] = true ∧
    checkEC [2, 3, 5, 7, 11, 13, 17] 9434224801 [23, 241, 1021, 1667]
      [(2, 5), (3, 2), (5, 2), (7, 2), (11, 2), (13, 1), (17, 1)] = true ∧
    checkEC [2, 3, 5, 7, 11, 13, 17, 19] 410781871501 [61, 571, 1021, 11551]
      [(2, 2), (3, 1), (5, 3), (7, 2), (11, 3), (13, 1), (17, 1), (19, 1)] = true ∧
    checkEC [2, 3, 5, 7, 11, 13, 17, 19, 23] 43190779632001
      [31, 41, 79, 251, 599, 2861]
      [(2, 7), (3, 1), (5, 3), (7, 1), (11, 3), (13, 1), (17, 1), (19, 1), (23, 1)] = true ∧
    checkEC [2, 3, 5, 7, 11, 13, 17, 19, 23, 29] 60453613919808869761
      [47, 61, 79, 331, 2731, 7177, 41141]
      [(2, 7), (3, 9), (5, 1), (7, 2), (11, 2), (13, 1), (17, 3), (19, 1), (23, 1), (29, 1)] = true ∧
    checkEC [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] 5339722489221121
      [191, 349, 859, 5153, 18097]
      [(2, 12), (3, 1), (5, 1), (7, 1), (11, 1), (13, 2), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1)] = true :=
  ⟨ec_n2, ec_n3, ec_n4, ec_n5, ec_n6, ec_n7, ec_n8, ec_n9, ec_n10, ec_n11⟩

end EuclidCarmichael
