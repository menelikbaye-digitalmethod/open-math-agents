import Mathlib

/-!
# Excluding 105 as a divisor in Euler's form

Source: https://math.stackexchange.com/questions/3563821
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We formalize one stated exclusion for odd perfect numbers. In the Euler
form p^k m² with p a prime congruent to one modulo four, divisibility by
105 gives the divisor 2205. Its divisor sum exceeds twice its value,
and this prevents the larger number from being perfect.
-/

namespace OMA.S_mse_3563821

open scoped ArithmeticFunction.sigma

theorem main : ∀ p k m : ℕ, p.Prime → p%4 = 1 → 0 < m →
    σ 1 (p^k*m^2) = 2*(p^k*m^2) → ¬ 105 ∣ p^k*m^2 := by
  sorry

end OMA.S_mse_3563821