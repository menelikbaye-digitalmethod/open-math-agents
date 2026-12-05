import Mathlib

/-!
# Two prime-gap consequences of Goldbach and Legendre

Source: https://math.stackexchange.com/questions/3131506
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

A prime-sum representation of 2n implies a prime in [n, 2n-2],
strictly above n when n is composite. If p starts a prime gap in
[n^2, (n+1)^2), the Legendre witness in ((n+1)^2, (n+2)^2) bounds
the next prime q, giving q/p < ((n+2)/n)^2 by cross multiplication.
-/

namespace OMA.S_mse_3131506

theorem main :
    (∀ n a b : ℕ, a.Prime → b.Prime → a+b = 2*n →
      ∃ p : ℕ, p.Prime ∧ n ≤ p ∧ p ≤ 2*n-2 ∧ (¬ n.Prime → n < p)) ∧
    (∀ n p q r : ℕ, 0 < n → n^2 ≤ p → p < (n+1)^2 →
      (n+1)^2 < r → r < (n+2)^2 → r.Prime →
      (∀ s : ℕ, p < s → s < q → ¬ s.Prime) →
      q*n^2 < p*(n+2)^2) := by
  sorry

end OMA.S_mse_3131506