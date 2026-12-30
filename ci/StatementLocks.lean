import EuclidCarmichael

/- Compare the elaborated statements before reduction. Two distinct successful
   checkEC calls can both reduce to true, so type checking alone would miss
   a change in the witness data. -/
namespace StatementLocks
open EuclidCarmichael

#guard_expr (type_of% hasDivisorFrom_add) =ₛ
  ∀ (n d f1 f2 : Nat), hasDivisorFrom n d f1 = false →
    hasDivisorFrom n (d + 2 * f1) f2 = false → hasDivisorFrom n d (f1 + f2) = false

#guard_expr (type_of% hasDivisorFrom_extend) =ₛ
  ∀ (n d f fuel : Nat), hasDivisorFrom n d f = false →
    n < (d + 2 * f) * (d + 2 * f) → hasDivisorFrom n d fuel = false

#guard_expr (type_of% isPrimeBool_of_fuel) =ₛ
  ∀ (n f : Nat), 3 ≤ n → n % 2 = 1 → n < (3 + 2 * f) * (3 + 2 * f) →
    hasDivisorFrom n 3 f = false → isPrimeBool n = true

#guard_expr (type_of% hasDivisorFrom_sound) =ₛ
  ∀ (n d fuel : Nat), d % 2 = 1 → 3 ≤ d → hasDivisorFrom n d fuel = false →
    ∀ k : Nat, d ≤ k → k % 2 = 1 → k * k ≤ n → (k - d) / 2 < fuel → ¬ (k ∣ n)

#guard_expr (type_of% isPrimeBool_sound) =ₛ
  ∀ n : Nat, isPrimeBool n = true → 2 ≤ n ∧ ∀ k : Nat, 2 ≤ k → k < n → ¬ (k ∣ n)

#guard_expr (type_of% first_11_primes_ok) =ₛ
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31].all isPrimeBool = true

theorem witnesses :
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
  all_ec_n2_to_n11

#guard_expr (type_of% all_ec_n2_to_n11) =ₛ (type_of% witnesses)
#guard_expr (type_of% witnesses) =ₛ
  (type_of% ec_n2) ∧ (type_of% ec_n3) ∧ (type_of% ec_n4) ∧ (type_of% ec_n5) ∧
  (type_of% ec_n6) ∧ (type_of% ec_n7) ∧ (type_of% ec_n8) ∧ (type_of% ec_n9) ∧
  (type_of% ec_n10) ∧ (type_of% ec_n11)

-- Check the defining equations on arbitrary inputs, including all base cases.
theorem certificate (ps : List Nat) (N : Nat) (qs : List Nat) (pes : List (Nat × Nat)) :
    checkEC ps N qs pes =
      ((3 ≤ qs.length) && isStrictlyInc qs && qs.all isPrimeBool && (listProd qs == N) &&
       qs.all (fun q => (N - 1) % (q - 1) == 0) && (pes.map Prod.fst == ps) &&
       pes.all (fun pe => 1 ≤ pe.2) && (powProd pes == N - 1)) := rfl

theorem products (x p e : Nat) (xs : List Nat) (pes : List (Nat × Nat)) :
    listProd [] = 1 ∧ listProd (x :: xs) = x * listProd xs ∧
    powProd [] = 1 ∧ powProd ((p, e) :: pes) = p ^ e * powProd pes :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem increasing (x y : Nat) (xs : List Nat) :
    isStrictlyInc [] = true ∧ isStrictlyInc [x] = true ∧
    isStrictlyInc (x :: y :: xs) = ((x < y) && isStrictlyInc (y :: xs)) :=
  ⟨rfl, rfl, rfl⟩

theorem primality (n : Nat) :
    isPrimeBool n = (if n < 2 then false else if n == 2 then true
      else if n % 2 == 0 then false else !hasDivisorFrom n 3 n) := rfl

theorem division (n d f : Nat) :
    hasDivisorFrom n d 0 = false ∧
    hasDivisorFrom n d (f + 1) =
      (if d * d > n then false else if n % d == 0 then true else hasDivisorFrom n (d + 2) f) :=
  ⟨rfl, rfl⟩

end StatementLocks
