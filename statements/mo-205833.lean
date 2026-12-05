import Mathlib

/-!
# A one-row logarithmic optimization
For the optimization in the question, take one row and two columns with
positive coefficients a ≤ b. The objective is at most log b, attained by
putting all weight on the second column.

Source: https://mathoverflow.net/questions/205833
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_205833

theorem main : ∀ a b t : ℝ, 0 < a → a ≤ b → 0 ≤ t → t ≤ 1 →
    Real.log (t*a+(1-t)*b) ≤ Real.log b := by sorry

end OMA.S_mo_205833