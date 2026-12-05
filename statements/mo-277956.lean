import Mathlib

/-!
# At what point does exponential integral coincide with exponential?

Source: https://mathoverflow.net/questions/277956
Credit: @yhay81

The question looks for the solution (approximately `0.434818204`) of `E₁(x) = e^{-x}`, where
`E₁(x) = ∫_x^∞ e^{-t}/t dt` is the exponential integral, and states that the function `x E₁(x)`
attains its maximum (on `x > 0`) at this point.

Stated here: that claim. If `x₀ > 0` and `E₁(x₀) = e^{-x₀}`, then `x E₁(x) ≤ x₀ E₁(x₀)` for every
`x > 0`; moreover such an `x₀` is unique.

Not stated here: that such an `x₀` exists, its numerical value, and the question itself, whether
this constant is known or studied (or has a closed form).
-/

namespace OMA.S_mo_277956

/-- The exponential integral `E₁(x) = ∫_x^∞ e^{-t}/t dt`. -/
noncomputable def E1 (x : ℝ) : ℝ := ∫ t in Set.Ioi x, Real.exp (-t) / t

/-- `x E₁(x)` is maximal at the (unique) positive solution of `E₁(x) = e^{-x}`. -/
theorem main :
    (∀ x₀ : ℝ, 0 < x₀ → E1 x₀ = Real.exp (-x₀) → ∀ x : ℝ, 0 < x → x * E1 x ≤ x₀ * E1 x₀) ∧
      ∀ x₀ x₁ : ℝ, 0 < x₀ → 0 < x₁ → E1 x₀ = Real.exp (-x₀) → E1 x₁ = Real.exp (-x₁) →
        x₀ = x₁ := by
  sorry

end OMA.S_mo_277956
