import Mathlib

/-!
# OEIS A357614: least unused k ≠ j sharing a factor with j = a(n) + prime(n)

Source: https://oeis.org/A357614
Credit: Sudharsan Rajendiran

A357614 (offset 1) is the lexicographically earliest infinite sequence of distinct positive integers
such that `a(n+1)` is the least `k ≠ j` for which `gcd(k, j) > 1`, where `j = a(n) + prime(n)`; it
starts `1, 6, 3, 2, 12, 46, 118, 5, 4, 9`. The entry conjectures that it is a permutation of the
positive integers.

Conventions: `a(1) = 1` (forced by lexicographic minimality, and confirmed by the data), and
`a(n+1)` is the least positive integer `k` that has not occurred earlier, with `k ≠ j` and
`gcd(k, j) > 1`. Such a `k` always exists (all large multiples of `j` qualify), so this greedy
choice never gets stuck and gives the lexicographically earliest infinite sequence; it reproduces
the first 2000 terms of the b-file. `prime(n)` is `Nat.nth Nat.Prime (n - 1)`. `terms k` lists
`a(1), ..., a(k+1)`, newest first, and `a n := (terms (n - 1)).headD 0` for `n ≥ 1` (`a 0 = 0` is
a placeholder outside the offset). A permutation of the positive integers is stated as
`Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a357614

/-- The term following the earlier terms `l` (newest first), where `j` is `a(n) + prime(n)`. -/
noncomputable def next (l : List ℕ) (j : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ k ≠ j ∧ 1 < Nat.gcd k j}

/-- `terms k` lists `a(1), ..., a(k+1)`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) ((terms k).headD 0 + Nat.nth Nat.Prime k) :: terms k

/-- A357614(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ := if n = 0 then 0 else (terms (n - 1)).headD 0

/-- Conjecture: A357614 is a permutation of the positive integers. -/
theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a357614
