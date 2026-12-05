import Mathlib

/-!
# A099617: Denominators of the coefficients in the Taylor expansion of sec(x) + tan(x) around x=0.

Source: https://oeis.org/A099617
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Drafted in an earlier generic agent run; audited against the source statement before submission.

Conjecture: For `n >= 0`, `a(n + 1) / (n + 1)` is the denominator of the `n`-th term of the
Taylor expansion of `1 / (1 + sin(x))` around `x = 0`.
-/

namespace OMA.S_oeis_a099617

/-- The function `sec(x) + tan(x)`. -/
noncomputable def secPlusTan (x : ℝ) : ℝ :=
  (Real.cos x)⁻¹ + Real.tan x

/-- The function `1 / (1 + sin(x))`. -/
noncomputable def invOnePlusSin (x : ℝ) : ℝ :=
  (1 + Real.sin x)⁻¹

theorem main :
    ∀ n : ℕ,
      ∃ q₁ q₂ : ℚ,
        (q₁ : ℝ) = iteratedDeriv (n + 1) secPlusTan 0 / ((n + 1).factorial : ℝ) ∧
        (q₂ : ℝ) = iteratedDeriv n invOnePlusSin 0 / (n.factorial : ℝ) ∧
        q₁.den = (n + 1) * q₂.den := by
  sorry

end OMA.S_oeis_a099617
