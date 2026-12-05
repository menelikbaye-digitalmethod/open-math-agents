import Mathlib

/-!
# Trailing base-b digits of a factorial
The question asks how to compute individual digits of N! in a small base.
For any base b ≥ 2, if b^m ≤ N then the lowest m base-b digits of N! are
zero, expressed as a remainder identity.

Source: https://mathoverflow.net/questions/42046
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_42046

theorem main : ∀ b m n : ℕ, 2 ≤ b → b^m ≤ n → n.factorial % b^m = 0 := by sorry

end OMA.S_mo_42046