import Mathlib

/-!
# OEIS A352943: Smallest unused number sharing a factor with the sum of the two largest previous terms

Source: https://oeis.org/A352943
Credit: Sudharsan Rajendiran

A352943 (offset 1): `a(1) = 1`, `a(2) = 2`; for `n > 2`, `a(n)` is the smallest positive number
that has not appeared that shares a factor with the sum of the largest and second largest value
of all previous terms. The OEIS entry states that the sequence is conjectured to be a permutation
of the positive integers.

Conventions: the earlier terms `l` are distinct, so the largest and second largest values are the
first two entries of `l` sorted in decreasing order. Sharing a factor with `m` means
`1 < Nat.gcd k m`. The sum `m` is at least 3, so the set of admissible candidates is nonempty (it
contains all large multiples of `m`), and the next term is taken as its `sInf`. `terms k` lists
the first `k + 2` terms, newest first. A permutation of the positive integers is stated as
`Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a352943

/-- The sum of the largest and second largest entries of `l`. -/
def top2 (l : List ℕ) : ℕ :=
  (l.insertionSort (· ≥ ·)).getD 0 0 + (l.insertionSort (· ≥ ·)).getD 1 0

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ 1 < Nat.gcd k (top2 l)}

/-- The first `k + 2` terms of A352943, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A352943(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a352943
