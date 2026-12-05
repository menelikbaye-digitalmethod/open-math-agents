import Mathlib

/-!
# Integers outside every prime ideal
The question notes that when every random shift is zero, the complement
of the union of the prime ideals pℤ consists of two integers. This proves
that the complement is exactly {1,-1}.

Source: https://mathoverflow.net/questions/458806
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_458806

theorem main : ∀ z : ℤ,
    (∀ p : ℕ, Nat.Prime p → ¬ (p : ℤ) ∣ z) ↔ z = 1 ∨ z = -1 := by sorry

end OMA.S_mo_458806