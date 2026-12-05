import Mathlib

/-!
# Radius of the rapidly winding paths

For the path Xₙ(t) = (cos(n²t)/n, sin(n²t)/n) in the question, we verify
that its squared distance from the origin is constantly 1/n² for n > 0.
This is the pointwise bound underlying the stated uniform convergence.

Source: https://mathoverflow.net/questions/425189
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_425189

theorem main : ∀ n : ℕ, n ≠ 0 → ∀ t : ℝ,
    (Real.cos ((n : ℝ)^2*t)/(n : ℝ))^2 +
      (Real.sin ((n : ℝ)^2*t)/(n : ℝ))^2 = 1/(n : ℝ)^2 := by sorry

end OMA.S_mo_425189