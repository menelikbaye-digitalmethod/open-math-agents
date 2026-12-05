import Mathlib

/-!
# A recursion which defines polynomials with integer coefficients?

Source: https://mathoverflow.net/questions/361598

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For the displayed prime-index formula in the question, these are its
p = 3 and p = 5 polynomial evaluations. This checks the two explicit
examples, not the integrality conjecture for the recursion in general.
-/
namespace OMA.S_mo_361598

theorem main : ∀ q : ℚ,
    ((1/3 : ℚ) * 3 * (-q) = -q) ∧
    ((1/5 : ℚ) * 5 * (-q) * (1+q+q^2) +
      (1/5 : ℚ) * 10 * (-q)^2 = -q*(1-q+q^2)) := by
  sorry
end OMA.S_mo_361598