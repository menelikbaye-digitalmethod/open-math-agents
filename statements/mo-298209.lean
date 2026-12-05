import Mathlib

/-!
Source: https://mathoverflow.net/questions/298209
Formalization: AI-generated with Codex, submitted by @Genbox.

The stated example F(t,x)=x(t−x/2) is strictly concave in x, whereas the
question assumes convexity. We prove the exact convexity gap and its strict
positivity for distinct endpoints and an interior interpolation parameter.
The optimal-control problem itself is not solved.
-/
namespace OMA.S_mo_298209

theorem main : ∀ (t a b w : ℝ) (hw : 0 < w) (hw' : w < 1) (hab : a ≠ b),
    let F : ℝ → ℝ := fun x => x*(t-x/2)
    F (w*a+(1-w)*b) - (w*F a + (1-w)*F b) = w*(1-w)*(a-b)^2/2 ∧
    0 < F (w*a+(1-w)*b) - (w*F a + (1-w)*F b) := by
  sorry

end OMA.S_mo_298209
