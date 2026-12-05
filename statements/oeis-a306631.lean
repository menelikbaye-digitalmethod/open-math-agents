import Mathlib

/-!
# A306631: inverse of the Hardy-Ramanujan asymptotic partition function

Source: https://oeis.org/A306631

Credit: @max-otc

Claim: a(p(n)) = n for all n > 9, where p(n) is the number of partitions of n (A000041) and a is A306631 (offset 2).
Conventions: a(m) is the nearest integer to the real x ≥ 6/π² with f(x) = m, where f(x) = exp(π√(2x/3))/(4x√3).
This x equals 6·W₋₁(-π/(2√2·3^(3/4)·√m))²/π², which is the OEIS formula. f is increasing on x ≥ 6/π² and f(6/π²) ≈ 1.75, so x is the infimum of {x ≥ 6/π² | m ≤ f x} for m ≥ 2.
Not stated here: the table values of a, which are only illustrations. Mathlib has no Lambert W, so the formula is expressed through this inverse.
-/

namespace OMA.S_oeis_a306631

/-- The Hardy-Ramanujan asymptotic partition function. -/
noncomputable def f (x : ℝ) : ℝ :=
  Real.exp (Real.pi * Real.sqrt (2 * x / 3)) / (4 * x * Real.sqrt 3)

/-- A306631: nearest integer to the inverse of `f` on the increasing branch x ≥ 6/π². -/
noncomputable def a (m : ℕ) : ℤ :=
  round (sInf {x : ℝ | 6 / Real.pi ^ 2 ≤ x ∧ (m : ℝ) ≤ f x})

theorem main : ∀ n : ℕ, 9 < n → a (Fintype.card (Nat.Partition n)) = (n : ℤ) := by
  sorry

end OMA.S_oeis_a306631
