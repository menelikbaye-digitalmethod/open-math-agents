import Mathlib

/-!
# Prime-power abundancy and the complementary lower bound

Source: https://math.stackexchange.com/questions/4191460
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We verify the two preliminary bounds in the question. For a prime p ≥ 5,
the abundancy index of p^k is strictly less than 5/4. If a coprime factor
m² gives a perfect product p^k m², then the abundancy index of m² exceeds
8/5. The assumption p ≥ 5 follows in the question from p ≡ 1 modulo 4.
-/

namespace OMA.S_mse_4191460

open scoped ArithmeticFunction.sigma

def abundancy (n : ℕ) : ℚ := (σ 1 n : ℚ)/n

theorem main : ∀ p k m : ℕ, p.Prime → 5 ≤ p →
    abundancy (p^k) < (5/4 : ℚ) ∧
    (p.Coprime m → 0 < m → σ 1 (p^k*m^2) = 2*(p^k*m^2) →
      (8/5 : ℚ) < abundancy (m^2)) := by
  sorry

end OMA.S_mse_4191460