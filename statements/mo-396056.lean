import Mathlib

/-!
# Distance from a point on the real line

For X=ℝ and K={0}, every positive ε admits ε₁=ε/2 such that distance to K
has nonzero derivative throughout the annulus ε₁<|x|<ε. This is the
one-dimensional singleton case of the question, not the general Alexandrov
space result.

Source: https://mathoverflow.net/questions/396056
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_396056

theorem main : ∀ ε : ℝ, 0 < ε → ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ < ε ∧
  ∀ x : ℝ, ε₁ < |x| → |x| < ε → deriv (fun y : ℝ => |y|) x ≠ 0 := by sorry

end OMA.S_mo_396056