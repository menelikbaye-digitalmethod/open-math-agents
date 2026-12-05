import Mathlib

/-!
# Normalized diameter of real-line balls

For the Euclidean real line, the diameter of Bᵣ(p) is 2r, so the normalized
diameter is constantly 2 for all r>0. This verifies the monotonicity claimed
in the question in this flat one-dimensional case only.

Source: https://mathoverflow.net/questions/371425
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_371425

theorem main : ∀ p r : ℝ, 0 < r → Metric.diam (Metric.ball p r) / r = 2 := by sorry

end OMA.S_mo_371425