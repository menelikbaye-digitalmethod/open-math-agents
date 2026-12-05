import Mathlib

/-!
# The gamma integral and the Möbius exponential series

Source: https://mathoverflow.net/questions/194124
Credit: @edjez

The source asks how to simplify its double integral and recover the factor
formed from the Möbius function. The second identity gives a simplification
on each hyperbola of constant product. The third identifies the dilation sum
of the factor pointwise for every positive argument.
-/

namespace OMA.S_mo_194124

open Set MeasureTheory

/-- The factor appearing in the integrand, indexed by positive integers. -/
noncomputable def mobiusSeries (y : ℝ) : ℝ :=
  ∑' n : ℕ+, (ArithmeticFunction.moebius n : ℝ) * Real.exp (-(n : ℝ) * y)

theorem main :
    (∀ s : ℂ, 1 < s.re →
      (∫ x : ℝ in Ioi 0, ∫ y : ℝ in Ioi 0,
        ((x * y : ℝ) : ℂ) ^ (s - 1) / (Real.exp x - 1 : ℝ) * mobiusSeries y) =
        Complex.Gamma s ^ 2) ∧
    (∀ u : ℝ, 0 < u →
      (∫ x : ℝ in Ioi 0, mobiusSeries (u / x) / (Real.exp x - 1) / x) =
      ∫ t : ℝ in Ioi 0, Real.exp (-t - u / t) / t) ∧
    ∀ y : ℝ, 0 < y →
      HasSum (fun m : ℕ+ => mobiusSeries ((m : ℝ) * y)) (Real.exp (-y)) := by
  sorry

end OMA.S_mo_194124
