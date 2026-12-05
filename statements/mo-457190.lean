import Mathlib

/-!
# The exponential family in the functional equation
The question gives fₐ(x) = exp(a x) as an example. For a > 0 each fₐ is
strictly increasing, and choosing F(x,y) = x+y and a₁(a) = a₂(a) = a
satisfies the equation. The positivity restriction ensures monotonicity.

Source: https://mathoverflow.net/questions/457190
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_457190

theorem main : ∀ a : ℝ, 0 < a →
    StrictMono (fun x : ℝ => Real.exp (a*x)) ∧
    ∀ x y : ℝ, Real.exp (a*(x+y)) = Real.exp (a*x) * Real.exp (a*y) := by sorry

end OMA.S_mo_457190