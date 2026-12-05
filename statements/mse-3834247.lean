import Mathlib

/-!
# Necessary conditions when Euler's totient divides the predecessor

Source: https://math.stackexchange.com/questions/3834247

The question asks for necessary conditions on composite N satisfying
φ(N) ∣ N - 1. Here are four such conditions. The final one says no
prime factor of N can divide one less than any prime factor of N.
-/

namespace OMA.S_mse_3834247

theorem main : ∀ n : ℕ, 1 < n → ¬ n.Prime → n.totient ∣ n - 1 →
    Odd n ∧ Squarefree n ∧ Nat.Coprime n n.totient ∧
      ∀ p q : ℕ, p.Prime → q.Prime → p ∣ n → q ∣ n → ¬ p ∣ q - 1 := by
  sorry

end OMA.S_mse_3834247
