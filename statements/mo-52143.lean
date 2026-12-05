import Mathlib

/-!
# Constant forcing for the scaled Poisson equation

Source: https://mathoverflow.net/questions/52143

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For constant forcing c, the quadratic function below satisfies the scaled
Poisson equation everywhere and vanishes on the unit circle. The general
nonconstant forcing problem is not addressed.
-/
namespace OMA.S_mo_52143

theorem main : ∀ (d₁ d₂ c : ℝ), 0 < d₁ → 0 < d₂ →
    let u := fun x y : ℝ => c * (x^2 + y^2 - 1) / (2*(d₁+d₂))
    (∀ x y, HasDerivAt (fun t => u t y) (c*x/(d₁+d₂)) x ∧
            HasDerivAt (fun t => u x t) (c*y/(d₁+d₂)) y) ∧
    (∀ x y, d₁ * (c/(d₁+d₂)) + d₂ * (c/(d₁+d₂)) = c ∧
            HasDerivAt (fun t => c*t/(d₁+d₂)) (c/(d₁+d₂)) x ∧
            HasDerivAt (fun t => c*t/(d₁+d₂)) (c/(d₁+d₂)) y) ∧
    (∀ x y, x^2+y^2=1 → u x y = 0) := by
  sorry
end OMA.S_mo_52143