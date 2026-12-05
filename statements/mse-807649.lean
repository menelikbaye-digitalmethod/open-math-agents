import Mathlib

/-!
# Gaps one and two between positive perfect powers

Source: https://math.stackexchange.com/questions/807649
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

Both gap equations have explicit examples with mixed exponents.
Neither gap can occur when the two exponents are even, because
the two powers are then positive squares.
-/

namespace OMA.S_mse_807649

theorem main :
    (∀ x y u v : ℕ, 0 < x → 0 < y → Even u → Even v →
      y^v < x^u → y^v+3 ≤ x^u) ∧
    (2:ℕ)^3+1 = 3^2 ∧ (5:ℕ)^2+2 = 3^3 := by
  sorry

end OMA.S_mse_807649