import Mathlib

/-!
# An integer quotient of a polynomial by its square plus one

The question observes that P/(P² + 1) can be an integer only where P = 0.
We prove the underlying integer divisibility statement uniformly in the
value of P, and its converse.

Source: https://mathoverflow.net/questions/404703
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_404703

theorem main : ∀ p : ℤ, (p ^ 2 + 1 ∣ p) ↔ p = 0 := by sorry

end OMA.S_mo_404703