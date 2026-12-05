import Mathlib

/-!
# Nonconvex functions with bounded Lipschitz gradient and a unique global minimum

Source: https://mathoverflow.net/questions/315834
Credit: @harryxo

The question asks for examples of at least twice differentiable nonconvex functions
with a unique global minimum at the origin, several other local minima, bounded
gradient norm, and Lipschitz gradient.

Formalization notes
* The source asks for examples and leaves the dimension open. On the real line
  the gradient is the ordinary derivative.
* Twice differentiable means that the function and its derivative are both
  differentiable everywhere.
* Two distinct nonzero local minimizers witness the requested additional minima.
  The strict global minimum at zero makes both of these nonglobal.
* The paired construction gives a parameterized family and a symmetric pair of
  local minima, as preferred in the question.
-/

namespace OMA.S_mo_315834

theorem main : ∃ f : ℝ → ℝ,
    Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧
    ¬ ConvexOn ℝ Set.univ f ∧
    (∀ x : ℝ, x ≠ 0 → f 0 < f x) ∧
    (∃ x y : ℝ, x ≠ y ∧ x ≠ 0 ∧ y ≠ 0 ∧ IsLocalMin f x ∧ IsLocalMin f y) ∧
    (∃ M : ℝ, ∀ x, ‖deriv f x‖ ≤ M) ∧
    (∃ L : NNReal, LipschitzWith L (deriv f)) := by
  sorry

end OMA.S_mo_315834
