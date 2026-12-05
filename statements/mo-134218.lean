import Mathlib

namespace OMA.S_mo_134218

/-- https://mathoverflow.net/questions/134218
The scalar map A(x)=|x| is continuous and satisfies the analogue of the
question's exponential norm bound, but is not differentiable at zero. Thus
that bound alone does not imply differentiability or analyticity; no claim
is made about the unspecified functional A in the question.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main :
    (∀ x : ℝ, |(|x| : ℝ)| ≤ Real.exp |x| * |x|) ∧
    Continuous (abs : ℝ → ℝ) ∧ ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
  sorry

end OMA.S_mo_134218