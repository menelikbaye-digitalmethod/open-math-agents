import Mathlib

/-!
# The one-dimensional case of the inverse question
The question asks whether a surjective map with positive partial derivatives
and nonzero Jacobian is invertible. In dimension one, positivity of the
derivative and surjectivity imply bijectivity.

Source: https://mathoverflow.net/questions/429122
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_429122

theorem main : ∀ f : ℝ → ℝ, Function.Surjective f →
    (∀ x, 0 < deriv f x) → Function.Bijective f := by sorry

end OMA.S_mo_429122