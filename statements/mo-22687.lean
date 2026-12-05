import Mathlib

/-! # Nonlinear conjugate gradient update strategy by Dai and Yuan
Source: https://mathoverflow.net/questions/22687 -/

namespace OMA.S_mo_22687

/-- Strong Wolfe conditions for a one-dimensional line search. -/
def StrongWolfe (f g : ℝ → ℝ) (c₁ c₂ x d a : ℝ) : Prop :=
  0 < a ∧ f (x + a * d) ≤ f x + c₁ * a * (g x * d) ∧
    |g (x + a * d) * d| ≤ c₂ * |g x * d|

/-- An unrestricted initial beta would have to permit either stationary
termination or continuation with a defined Dai–Yuan denominator.
We disprove this necessary condition for the proposed guarantee, even for
bounded-below differentiable objectives with Lipschitz derivative. -/
theorem main :
    ∀ (f g : ℝ → ℝ), (∀ x, HasDerivAt f (g x) x) →
      (∃ m : ℝ, ∀ x, m ≤ f x) →
      (∃ L : ℝ, 0 ≤ L ∧ ∀ x y, |g x - g y| ≤ L * |x - y|) →
      ∀ (c₁ c₂ x₀ a₀ : ℝ), 0 < c₁ → c₁ < c₂ → c₂ < 1 →
        g x₀ ≠ 0 → StrongWolfe f g c₁ c₂ x₀ (-g x₀) a₀ →
        ∀ β₁ : ℝ,
          let d₀ := -g x₀
          let x₁ := x₀ + a₀ * d₀
          let d₁ := -g x₁ + β₁ * d₀
          g x₁ = 0 ∨ ∃ a₁ : ℝ, StrongWolfe f g c₁ c₂ x₁ d₁ a₁ ∧
            d₁ * (g (x₁ + a₁ * d₁) - g x₁) ≠ 0 := by
  sorry

end OMA.S_mo_22687
