import Mathlib
/-! # Two-spin maximum of the random quadratic sum
For n=2, the maximum over the four sign choices is the sum of the diagonal
entries plus the absolute value of the sum of the off-diagonal entries. This
is a pointwise identity, so it applies to every realization of the Gaussian
matrix in the question.
Source: https://mathoverflow.net/questions/253112
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_253112
def energy (a b c d s t : ℝ) : ℝ := s*a*s+s*b*t+t*c*s+t*d*t
theorem main : ∀ a b c d : ℝ,
  (∀ s t : ℝ, (s=1 ∨ s= -1) → (t=1 ∨ t= -1) →
    energy a b c d s t ≤ a+d+|b+c|) ∧
  ∃ s t : ℝ, (s=1 ∨ s= -1) ∧ (t=1 ∨ t= -1) ∧
    energy a b c d s t = a+d+|b+c| := by sorry
end OMA.S_mo_253112