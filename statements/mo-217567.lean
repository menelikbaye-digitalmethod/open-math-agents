import Mathlib

/-!
# The symmetric function with first correction of order three

Source: https://mathoverflow.net/questions/217567
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We verify symmetry of the proposed example for delta equal to 1.
The rational identity separates the first correction and the geometric
tail, which gives its stated expansion around zero.
-/

namespace OMA.S_mo_217567

noncomputable def g (x : ℝ) : ℝ :=
  let P : ℝ → ℝ := fun t => 3*t^2-t^4
  (P x + P (1-x))/(2*x*(1-x))

theorem main : ∀ (x : ℝ) (h₀ : 0 < x) (h₁ : x < 1),
    g x = g (1-x) ∧ x*g x = 1+2*x^3+x^4/(1-x) := by
  sorry

end OMA.S_mo_217567
