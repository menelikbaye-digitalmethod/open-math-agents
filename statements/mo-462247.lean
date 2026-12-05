import Mathlib

/-!
# Recurrences for two generating-function examples

The question lists the central binomial coefficients as an algebraic
power-series example and their squares as a D-finite example, and asks
about coefficient recurrences. These two polynomial-coefficient recurrences
hold for those sequences.

Source: https://mathoverflow.net/questions/462247
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_462247

theorem main : ∀ n : ℕ,
    (n+1) * Nat.choose (2*(n+1)) (n+1) = 2*(2*n+1)*Nat.choose (2*n) n ∧
    (n+1)^2 * (Nat.choose (2*(n+1)) (n+1))^2 =
      4*(2*n+1)^2*(Nat.choose (2*n) n)^2 := by sorry

end OMA.S_mo_462247