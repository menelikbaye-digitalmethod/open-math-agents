import Mathlib

/-!
# Simultaneous computation of the three Weber modular functions

Source: https://mathoverflow.net/questions/460424
Credit: @bry789123-star

The post recalls the three classical Weber modular functions
`f(τ) = e^{-πi/24} η((τ+1)/2)/η(τ)`, `f₁(τ) = η(τ/2)/η(τ)`, `f₂(τ) = √2 η(2τ)/η(τ)`
(`η` the Dedekind eta function) and uses the formula `f(τ) f₁(τ) f₂(τ) = √2`.
That formula is stated here, for every `τ` in the upper half-plane, with Mathlib's
Dedekind eta function `ModularForm.eta`. The post's own question (computing all three
functions with only two eta evaluations) is not what is stated.
-/

namespace OMA.S_mo_460424

/-- The Weber function `f(τ) = e^{-πi/24} η((τ+1)/2)/η(τ)`. -/
noncomputable def weberF (τ : ℂ) : ℂ :=
  Complex.exp (-(Real.pi * Complex.I) / 24) * ModularForm.eta ((τ + 1) / 2) / ModularForm.eta τ

/-- The Weber function `f₁(τ) = η(τ/2)/η(τ)`. -/
noncomputable def weberF1 (τ : ℂ) : ℂ :=
  ModularForm.eta (τ / 2) / ModularForm.eta τ

/-- The Weber function `f₂(τ) = √2 η(2τ)/η(τ)`. -/
noncomputable def weberF2 (τ : ℂ) : ℂ :=
  (Real.sqrt 2 : ℂ) * ModularForm.eta (2 * τ) / ModularForm.eta τ

theorem main : ∀ τ : ℂ, 0 < τ.im →
    weberF τ * weberF1 τ * weberF2 τ = (Real.sqrt 2 : ℂ) := by
  sorry

end OMA.S_mo_460424
