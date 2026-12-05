import Mathlib

/-!
# On frequency decay of an integral transform of a function

Source: https://mathoverflow.net/questions/425706 (Ali, 29 June 2022).
Credit: @CydeWeys

Suppose `f ∈ C^∞_c((-1, 1))` and assume that there exist constants `a, b > 0` such that
`‖∫ t : ℝ, f t * Complex.exp (τ * t ^ 2 + Complex.I * τ * t)‖ ≤ a * Real.exp (-b * |τ|)`
for all `τ ∈ ℝ`. Then `f = 0`.
-/

namespace OMA.S_mo_425706

open scoped ContDiff

theorem main :
    ∀ (f : ℝ → ℂ),
      ContDiff ℝ ∞ f →
      HasCompactSupport f →
      tsupport f ⊆ Set.Ioo (-1 : ℝ) 1 →
      (∃ a b : ℝ, 0 < a ∧ 0 < b ∧
        ∀ τ : ℝ,
          ‖∫ t : ℝ, f t * Complex.exp ((τ : ℂ) * (t : ℂ) ^ 2 + Complex.I * (τ : ℂ) * (t : ℂ))‖ ≤
            a * Real.exp (-b * |τ|)) →
      f = 0 := by
  sorry

end OMA.S_mo_425706
