import Mathlib

/-!
# Positive representatives of zero modulo p

The question asks for positive bounded coordinates of points over Fₚ. For the
projective point [0:1], we show that a positive integer representing the zero
coordinate must be at least p, while p and 1 represent its two coordinates.
Thus the stated positivity convention forces the bound B = p in this example.

Source: https://mathoverflow.net/questions/234100
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_234100

theorem main : ∀ p : ℕ, 1 < p →
    (∀ B : ℕ, B < p → ¬ ∃ a : ℕ, 1 ≤ a ∧ a ≤ B ∧ (a : ZMod p) = 0) ∧
    (p : ZMod p) = 0 ∧ (1 : ZMod p) ≠ 0 := by sorry

end OMA.S_mo_234100