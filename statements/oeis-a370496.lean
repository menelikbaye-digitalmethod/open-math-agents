import Mathlib

/-!
# OEIS A370496: least unused number coprime to the previous term, with coprime sopfr

Source: https://oeis.org/A370496
Credit: Sudharsan Rajendiran

A370496: `a(1) = 1`; for `n > 1`, `a(n)` is the smallest unused number such that `a(n)` is coprime
to `a(n-1)` and `sopfr(a(n))` is coprime to `sopfr(a(n-1))`, where `sopfr(k)` is the sum of the
primes dividing `k` with repetition (offset 1; data 1, 2, 3, 4, 5, 7, 6, 11, 8, 13, 9, 10, ...).
The entry (Scott R. Shannon) conjectures that the sequence is a permutation of the positive integers.

Conventions: `sopfr 1 = 0`, so the rule cannot produce `a(2)` (it would need `gcd(sopfr k, 0) = 1`,
i.e. `sopfr k = 1`, impossible); as in the entry program and data, `a(2) = 2` is seeded and the rule
applies from `n = 3` on. `terms k` is `[a(1), ..., a(k+2)]` in index order. The permutation
conjecture is `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`; `a 0` is junk and excluded.
-/

namespace OMA.S_oeis_a370496

/-- `sopfr k`: the sum of the prime factors of `k` with multiplicity (A001414). -/
def sopfr (k : ℕ) : ℕ := k.primeFactorsList.sum

/-- The next term after the list `L` of earlier terms. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ Nat.Coprime m (L.getLastD 1) ∧
    Nat.Coprime (sopfr m) (sopfr (L.getLastD 1))}

/-- `terms k = [a(1), ..., a(k+2)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1, 2]
  | k + 1 => terms k ++ [next (terms k)]

/-- A370496(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a370496
