import Mathlib

/-!
# OEIS A373999: coprime to the previous three terms, sharing a factor with an earlier one

Source: https://oeis.org/A373999
Credit: Sudharsan Rajendiran

A373999: `a(1..5) = 1, 2, 3, 5, 7`; for `n > 5`, `a(n)` is the smallest unused positive number that
is coprime to `a(n-1)`, `a(n-2)` and `a(n-3)` but has a common factor with at least one of
`a(1), ..., a(n-4)` (offset 1; data 1, 2, 3, 5, 7, 4, 9, 25, 49, 8, ...). The entry (Scott R.
Shannon) conjectures that the sequence is a permutation of the positive integers.

Conventions: `terms k` is `[a(1), ..., a(k+5)]` in index order; for the list `L` of earlier terms,
`L.drop (L.length - 3)` are the last three terms and `L.take (L.length - 3)` the earlier ones.
The permutation conjecture is `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`; `a 0` is junk and excluded.
-/

namespace OMA.S_oeis_a373999

/-- The next term after the list `L = [a(1), ..., a(n-1)]`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ (∀ x ∈ L.drop (L.length - 3), Nat.Coprime m x) ∧
    ∃ x ∈ L.take (L.length - 3), 1 < Nat.gcd m x}

/-- `terms k = [a(1), ..., a(k+5)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1, 2, 3, 5, 7]
  | k + 1 => terms k ++ [next (terms k)]

/-- A373999(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a373999
