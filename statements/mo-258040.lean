import Mathlib

/-!
# Solutions of Blaschke product expression

Source: https://mathoverflow.net/questions/258040
Credit: @pankajarm

What is stated: for the Blaschke product of degree n ≥ 1,
B(z) = ∏_{j=1}^{n} (1 - conj(a_j) z) / (z - a_j), with all poles outside the unit circle
(|a_j| > 1 for each j), the question asks for the solutions of B(z) = 1 and of B(z) = -1, in
analogy with z ^ n = 1 and z ^ n = -1.  `main` says, for c = 1 and for c = -1: every solution of
B(z) = c lies on the unit circle (|z| = 1), and the equation has exactly n distinct solutions
(the solution set has cardinality n).  This is the exact analogue of the polynomial case, where
z ^ n = ±1 has n distinct solutions on the unit circle.
Reading choices: the a_j are a family `a : Fin n → ℂ` (repetitions allowed); `B a z` is the
product as written, with Lean's convention x / 0 = 0, so at a pole z = a_j one factor is 0 and
`B a z = 0`, which is never a solution; hence the solution set is the set of genuine solutions.
The count `Set.ncard` is the number of distinct solutions; n ≥ 1 is assumed (for n = 0 the product
is the constant 1).
Asks left out: a closed formula for the solutions in terms of the a_j (they are the n roots of the
degree n polynomial ∏ (1 - conj(a_j) z) - c ∏ (z - a_j), with no closed form in general).
How it is settled: proved; |B| < 1 inside and |B| > 1 outside the circle, and the degree n
polynomial above has simple roots because the logarithmic derivative of B does not vanish on the
circle.
-/

namespace OMA.S_mo_258040

open scoped ComplexConjugate

/-- The Blaschke product `∏ j, (1 - conj (a j) * z) / (z - a j)` of the question. -/
noncomputable def B {n : ℕ} (a : Fin n → ℂ) (z : ℂ) : ℂ :=
  ∏ j, (1 - conj (a j) * z) / (z - a j)

theorem main : ∀ (n : ℕ) (a : Fin n → ℂ), 0 < n → (∀ j, 1 < ‖a j‖) →
    ∀ c : ℂ, (c = 1 ∨ c = -1) →
      (∀ z : ℂ, B a z = c → ‖z‖ = 1) ∧ {z : ℂ | B a z = c}.ncard = n := by sorry

end OMA.S_mo_258040
