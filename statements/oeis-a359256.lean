import Mathlib

/-!
# OEIS A359256: least unused m such that every prime factor of a(n-1) + m divides m

Source: https://oeis.org/A359256
Credit: Sudharsan Rajendiran

A359256: `a(1) = 1`, `a(2) = 2`; for `n > 2`, `a(n)` is the smallest positive number which has not
appeared such that all the distinct prime factors of `a(n-1) + a(n)` are factors of `a(n)`
(offset 1; data 1, 2, 6, 3, 24, 8, 56, 42, 7, 336, ...). The entry (Scott R. Shannon) conjectures
that the sequence is a permutation of the positive integers.

Conventions: `terms k` is `[a(1), ..., a(k+2)]` in index order and `next L` is the next term after
the list `L` of earlier terms. The permutation conjecture is `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`;
`a 0` is junk and excluded.
-/

namespace OMA.S_oeis_a359256

/-- The next term after the list `L = [a(1), ..., a(n-1)]`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ ∀ p : ℕ, p.Prime → p ∣ L.getLastD 0 + m → p ∣ m}

/-- `terms k = [a(1), ..., a(k+2)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1, 2]
  | k + 1 => terms k ++ [next (terms k)]

/-- A359256(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a359256
