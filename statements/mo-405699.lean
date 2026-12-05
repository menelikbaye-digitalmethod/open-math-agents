import Mathlib

/-!
# The factorial series at s = 1
The question asks for a special function representing the series
∑ xᵐ/(m!)ˢ. For the special value s = 1, the series converges to exp x.

Source: https://mathoverflow.net/questions/405699
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_405699

theorem main : ∀ x : ℝ, HasSum (fun m : ℕ => x^m / (m.factorial : ℝ)) (Real.exp x) := by sorry

end OMA.S_mo_405699