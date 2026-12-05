import Mathlib

/-!
# Exact affine representation on the one-dimensional Boolean cube
The question asks for low-degree polynomial approximations to a threshold
function on {-1,1}ⁿ. When n = 1, a degree-at-most-one polynomial agrees with
the threshold function at both vertices, for arbitrary coefficients a,b.

Source: https://mathoverflow.net/questions/262980
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_262980

theorem main : ∀ a b : ℝ, ∃ u v : ℝ,
    ∀ x : ℝ, (x = -1 ∨ x = 1) →
      u*x+v = if 0 ≤ a*x+b then 1 else 0 := by sorry

end OMA.S_mo_262980