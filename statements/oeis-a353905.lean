import Mathlib

/-!
# OEIS A353905: least unused number sharing a factor with a(n-1) + the smallest unseen number

Source: https://oeis.org/A353905
Credit: Sudharsan Rajendiran

A353905: `a(1) = 1`; for `n > 1`, `a(n)` is the smallest positive number that has not appeared that
has a common factor with `a(n-1) + u`, where `u` is the smallest positive number not yet seen
(among `a(1), ..., a(n-1)`). The OEIS entry conjectures that the sequence is a permutation of the
positive integers. (The reported record and fixed-point counts in the first 100000 terms are
computational observations and are not stated.)

Conventions: a common factor means `gcd > 1`. `terms k` is the list of the first `k + 1` terms,
newest first, and `a n` (offset 1) reads term `n` from it. The permutation conjecture is
`Set.BijOn a` from the indices `n ≥ 1` onto the positive integers. The definitions reproduce the
listed data (checked numerically for 40 terms).
-/

namespace OMA.S_oeis_a353905

/-- The smallest positive number not in `L`. -/
noncomputable def unseen (L : List ℕ) : ℕ := sInf {u : ℕ | 0 < u ∧ u ∉ L}

/-- The next term after the terms `L` (newest first): the least positive `m` not in `L` with
`gcd(m, L[0] + unseen L) > 1`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ 1 < Nat.gcd m (L.getD 0 0 + unseen L)}

/-- The first `k + 1` terms, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A353905(n) (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a353905
