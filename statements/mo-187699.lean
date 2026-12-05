import Mathlib

/-!
# Divisor-partitions of a prime

For a prime p, every part dividing p is 1 or p. If a and b are their
respective multiplicities, a + pb = p exactly for (a,b) = (p,0) or (0,1).
Thus the question's divisor partitions of a prime are precisely the all-ones
partition and the one-part partition.

Source: https://mathoverflow.net/questions/187699
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_187699

theorem main : ∀ p : ℕ, Nat.Prime p →
    (∀ d : ℕ, d ∣ p → d = 1 ∨ d = p) ∧
    (∀ a b : ℕ, a + p * b = p ↔ (a = p ∧ b = 0) ∨ (a = 0 ∧ b = 1)) := by sorry

end OMA.S_mo_187699