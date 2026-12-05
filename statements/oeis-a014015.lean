import Mathlib

/-!
# A014015: Denominators of sign-alternating Egyptian fraction expansion of e - 2.

Source: https://oeis.org/A014015
Credit: @jsnider3

Formalizes the conjecture of Jon E. Schoenfield (Jun 22 2018) recorded in A014015:
lim_{n->infinity} log(a(n))/2^n = 0.9748...

Conventions:
* The greedy sign-alternating expansion e - 2 = 1/a(0) - 1/a(1) + 1/a(2) - ... is computed with
  remainders r(n) > 0: r(0) = e - 2, a(n) = floor(1/r(n)) (the largest denominator whose unit
  fraction does not fall short of the remainder), and r(n+1) = 1/a(n) - r(n). This reproduces the
  listed terms 1, 3, 19, 983, 1140455, 25739184407616, ... (checked with a separate program using
  60000-digit arithmetic); e - 2 is irrational, so no remainder vanishes.
* The entry notes that a(n) >= a(n-1)^2 + a(n-1), so log(a(n))/2^n is increasing; numerically it is
  0.97465 at n = 12 and 0.974775 at n = 15.
* `log` is the natural logarithm. The constant 0.9748... is given only by its leading digits, so it
  is read as: the limit exists and lies in the interval [0.9748, 0.9749).
-/

namespace OMA.S_oeis_a014015

/-- The remainders of the greedy sign-alternating Egyptian fraction expansion of e - 2. -/
noncomputable def r : ℕ → ℝ
  | 0 => Real.exp 1 - 2
  | n + 1 => 1 / (Nat.floor (1 / r n) : ℝ) - r n

/-- A014015: the denominators. -/
noncomputable def a (n : ℕ) : ℕ := Nat.floor (1 / r n)

/-- Schoenfield's conjecture recorded in A014015. -/
theorem main : ∃ L : ℝ, L ∈ Set.Ico (0.9748 : ℝ) 0.9749 ∧
    Filter.Tendsto (fun n : ℕ => Real.log (a n) / 2 ^ n) Filter.atTop (nhds L) := by
  sorry

end OMA.S_oeis_a014015
