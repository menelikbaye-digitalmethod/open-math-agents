import Mathlib

/-!
# A constant test function for the half-integral operator

Source: https://math.stackexchange.com/questions/5091826
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

For the operator A in the question, apply it to the unit-norm
constant function on [0,1]. Its image is 2 sqrt(x) and has squared
L2 norm 2, giving an explicit test for the operator norm.
-/

namespace OMA.S_mse_5091826

noncomputable def imageOfOne (x : ℝ) : ℝ :=
  ∫ y in (0:ℝ)..x, (Real.sqrt (x-y))⁻¹

theorem main :
    (∀ x : ℝ, 0 ≤ x → imageOfOne x = 2*Real.sqrt x) ∧
    (∫ x in (0:ℝ)..1, (imageOfOne x)^2) = 2 := by
  sorry

end OMA.S_mse_5091826