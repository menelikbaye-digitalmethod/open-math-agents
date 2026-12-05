import Mathlib

/-! # Mapping nonlinear systems into linear ones
Source: https://mathoverflow.net/questions/133070
-/
namespace OMA.S_mo_133070

theorem main :
    ∀ F : ℝ → ℝ, ContDiff ℝ ⊤ F →
      ∃ a : ℝ, ∃ f g : ℝ → ℝ,
        Function.LeftInverse g f ∧ Function.RightInverse g f ∧
        Differentiable ℝ f ∧ Differentiable ℝ g ∧
        ∀ x : ℝ, F (f x) = deriv f x * (a * x) := by sorry

end OMA.S_mo_133070
