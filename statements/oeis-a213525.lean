import Mathlib

/-!
# OEIS A213525: numbers not representable as the sum of three 9-gonal numbers

Source: https://oeis.org/A213525
Credit: Sudharsan Rajendiran

A213525 lists the positive integers that are not the sum of three 9-gonal numbers
`k(7k-5)/2` (A001106). The entry conjectures that exactly 5282 positive numbers are not such a
sum (i.e. the sequence is finite with 5282 terms).

Conventions: the 9-gonal numbers are `k(7k-5)/2` for `k ≥ 0`, so `0` is allowed as a summand
(as in the entry's Mathematica program); in `ℕ`, `7 * 0 - 5` truncates to `0`, which still gives
the value `0` at `k = 0`. The claim is `Set.ncard S = 5282` for the set `S` of non-representable
positive integers; since `Set.ncard` of an infinite set is `0`, this also asserts that `S` is
finite.
-/

namespace OMA.S_oeis_a213525

/-- The `k`-th 9-gonal number `k(7k-5)/2`. -/
def nonagonal (k : ℕ) : ℕ := k * (7 * k - 5) / 2

/-- The set of positive integers that are not the sum of three 9-gonal numbers. -/
def S : Set ℕ :=
  {n : ℕ | 0 < n ∧ ¬ ∃ a b c : ℕ, n = nonagonal a + nonagonal b + nonagonal c}

theorem main : S.ncard = 5282 := by
  sorry

end OMA.S_oeis_a213525
