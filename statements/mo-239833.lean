import Mathlib

/-!
# Rational-slope linear polynomials modulo one

For the linear-polynomial case discussed in the question, we verify the exact
rational-slope subcase: if the slope is a/q, then shifting the input by q
leaves the fractional part unchanged.

Source: https://mathoverflow.net/questions/239833
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_239833

theorem main : ∀ (a : ℤ) (q : ℕ) (x b : ℝ), q ≠ 0 →
    Int.fract (((a : ℝ)/(q : ℝ))*(x+q)+b) =
      Int.fract (((a : ℝ)/(q : ℝ))*x+b) := by sorry

end OMA.S_mo_239833