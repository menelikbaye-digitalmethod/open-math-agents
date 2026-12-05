import Mathlib

/-!
Source: https://mathoverflow.net/questions/268138
Formalization: AI-generated with Codex, submitted by @Genbox.

The first-order rational recurrence a₀=1, aₙ₊₁=2(2n+1)/(n+1) aₙ has the
central binomial coefficients as its unique solution, hence all terms are
integers. This is one explicit family; it does not decide integrality for
arbitrary P-recursive sequences.
-/

namespace OMA.S_mo_268138

theorem main : ∀ a : ℕ → ℚ, a 0 = 1 →
    (∀ n, a (n+1) = (2 * (2 * (n : ℚ) + 1) / ((n : ℚ) + 1)) * a n) →
    (∀ n, a n = (Nat.centralBinom n : ℚ)) ∧ (∀ n, ∃ z : ℤ, a n = z) := by
  sorry

end OMA.S_mo_268138