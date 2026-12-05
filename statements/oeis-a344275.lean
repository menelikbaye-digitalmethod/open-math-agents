import Mathlib

/-!
# A344275: Denominators of worst rational approximations to the golden ratio.

Source: https://oeis.org/A344275
Credit: @timlantin

The entry (Jeffrey Shallit, May 13 2021; offset 1; data 1, 4, 9, 12, 17, 22, 25, 30, 38, ...)
defines the sequence in its first comment:

  These are positive integers k such that ||k*phi||/k > ||m*phi||/m for all integers m > k,
  where phi = (1+sqrt(5))/2 is the golden ratio, and ||x|| is the distance from x to the
  nearest integer.

and its second comment is the problem:

  Conjecture: difference of consecutive terms is always a Fibonacci number.

Conventions.
* `phi` is `Real.goldenRatio`, the entry's `(1+sqrt(5))/2`.
* `||x||` is `|x - round x|` (`round_le` shows this is the least `|x - z|` over integers `z`, so
  the rounding convention at half-integers is immaterial).
* The inequality is strict and quantifies over all integers `m > k`, as in the entry.
* The sequence lists the terms in increasing order, so two terms `k < k'` are consecutive when no
  term lies strictly between them, and their difference is `k' - k`. The clause -is a Fibonacci number-
  is `∃ n, k' - k = Nat.fib n` (the difference is positive, so `F(0) = 0` plays no role).
-/

namespace OMA.S_oeis_a344275

/-- `||x||`: the distance from `x` to the nearest integer. -/
noncomputable def nearestDist (x : ℝ) : ℝ := |x - round x|

/-- `k` is a term of A344275: a positive integer with `||k*phi||/k > ||m*phi||/m` for all
integers `m > k`. -/
def IsTerm (k : ℕ) : Prop :=
  0 < k ∧ ∀ m : ℕ, k < m →
    nearestDist ((m : ℝ) * Real.goldenRatio) / (m : ℝ) <
      nearestDist ((k : ℝ) * Real.goldenRatio) / (k : ℝ)

theorem main : ∀ k k' : ℕ, IsTerm k → IsTerm k' → k < k' →
    (∀ m : ℕ, k < m → m < k' → ¬ IsTerm m) → ∃ n : ℕ, k' - k = Nat.fib n := by
  sorry

end OMA.S_oeis_a344275
