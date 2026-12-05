import Mathlib

/-!
# One-dimensional block similarity condition
The question asks when the indicated block similarity can yield a matrix
whose lower-right block equals the upper-left plus upper-right minus
lower-left. When the blocks are scalars and the change of basis is t ≠ 0,
this condition is equivalent to a quadratic equation in t.

Source: https://mathoverflow.net/questions/271912
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_271912

theorem main : ∀ a b c d t : ℝ, t ≠ 0 →
    (d = a+b/t-t*c ↔ c*t^2+(d-a)*t-b=0) := by sorry

end OMA.S_mo_271912