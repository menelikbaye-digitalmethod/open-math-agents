import Mathlib

/-!
# The conformal map from the interior of an ellipse to the interior of the unit disk

Source: https://mathoverflow.net/questions/369607
Credit: @green1052

Henrici (Applied and computational complex analysis, Vol. 3, Examples 5 and 7) gives, for `a, b > 0`
with `a² - b² = 1` and `ρ > 1` defined by `ρ + ρ⁻¹ = 2a`, the conformal map from the interior of the
ellipse `x²/a² + y²/b² ≤ 1` onto the unit disk as the series
`h(z) = (4/h'(0)) ∑_m (-1)^m T_{2m+1}(z) / (ρ^{4m+2} - ρ^{-4m-2})`, where `T_n` is the `n`-th Chebyshev
polynomial of the first kind and `h'(0) = (4 ∑_m (2m+1) / (ρ^{4m+2} - ρ^{-4m-2}))^{1/2}`. The question
asks to check this formula and, specifically, how to show `|h(z)| < 1` for `z` in the ellipse. This file
states that claim.

Conventions (the source leaves them implicit):
* The source writes the ellipse with `≤` but calls it the interior twice; the strict inequality can only
  hold there (`|h| = 1` on the boundary), so the claim is stated for the open ellipse.
* The series are sums over all `m : ℕ`.
* The second part of the question (the image of a boundary arc) asks for no definite statement and is
  not formalised.
-/

namespace OMA.S_mo_369607

/-- The interior of the ellipse with semiaxes `a` and `b`. -/
def Ellipse (a b : ℝ) : Set ℂ := {z | (z.re / a) ^ 2 + (z.im / b) ^ 2 < 1}

/-- The coefficients of Henrici's series, `1 / (ρ^{4m+2} - ρ^{-4m-2})`. -/
noncomputable def c (ρ : ℝ) (m : ℕ) : ℝ := 1 / (ρ ^ (4 * m + 2) - ρ ^ (-(4 * m + 2) : ℤ))

/-- Henrici's series `∑_m (-1)^m T_{2m+1}(z) / (ρ^{4m+2} - ρ^{-4m-2})`. -/
noncomputable def series (ρ : ℝ) (z : ℂ) : ℂ :=
  ∑' m : ℕ, ((-1 : ℝ) ^ m * c ρ m : ℂ) * (Polynomial.Chebyshev.T ℂ (2 * m + 1)).eval z

/-- `h'(0) = (4 ∑_m (2m+1) / (ρ^{4m+2} - ρ^{-4m-2}))^{1/2}`. -/
noncomputable def hprime (ρ : ℝ) : ℝ :=
  Real.sqrt (4 * ∑' m : ℕ, (2 * m + 1) * c ρ m)

/-- Henrici's map `h = (4 / h'(0)) ∑_m (-1)^m T_{2m+1}(z) / (ρ^{4m+2} - ρ^{-4m-2})`. -/
noncomputable def h (ρ : ℝ) (z : ℂ) : ℂ := (4 / hprime ρ) * series ρ z

/-- Henrici's series maps the interior of the ellipse into the unit disk. -/
theorem main :
    ∀ a b : ℝ, 0 < a → 0 < b → a ^ 2 - b ^ 2 = 1 →
      ∀ ρ : ℝ, 1 < ρ → ρ + ρ ⁻¹ = 2 * a →
        ∀ z ∈ Ellipse a b, ‖h ρ z‖ < 1 := by
  sorry

end OMA.S_mo_369607
