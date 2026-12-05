import Mathlib

/-!
# On integrals of products of Laguerre polynomials

Source: https://mathoverflow.net/questions/364908
Credit: @SantaDemolisher
-/

namespace OMA.S_mo_364908

open MeasureTheory Polynomial

/-- The classical Laguerre polynomial obtained by applying D − 1 to
X^k/k! a total of k times. -/
noncomputable def laguerre (k : ℕ) : ℝ[X] :=
  (fun p : ℝ[X] => derivative p - p)^[k] (C (1 / (k.factorial : ℝ)) * X ^ k)

/-- The two-variable integral over the part of the first quadrant
on or above the line with intercepts a₁ and a₂. -/
noncomputable def K (α₁ α₂ : ℕ) (a₁ a₂ : ℝ) : ℝ :=
  ∫ t in {t : ℝ × ℝ | 0 ≤ t.1 ∧ 0 ≤ t.2 ∧ 1 ≤ t.1 / a₁ + t.2 / a₂},
    Real.exp (-t.1 - t.2) *
      (-1 : ℝ) ^ α₁ * (laguerre α₁).eval (2 * t.1) *
      (-1 : ℝ) ^ α₂ * (laguerre α₂).eval (2 * t.2)

theorem main : ∀ (α₁ α₂ : ℕ) (a₁ a₂ : ℝ), 0 < a₁ → 0 < a₂ →
    0 ≤ K α₁ α₂ a₁ a₂ := by
  sorry

end OMA.S_mo_364908
