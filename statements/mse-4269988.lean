import Mathlib

/-!
# The factor gap in the intermediate cases

Source: https://math.stackexchange.com/questions/4269988
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

An integer strictly between the two factors forces their gap to be
at least two. The conditions below retain the prime-power and parity
constraints. The explicit witness concerns these arithmetic constraints,
with no assumption that the resulting product is perfect.
-/

namespace OMA.S_mse_4269988

theorem main :
    (∀ m t : ℤ, ∀ r : ℕ,
      min (2^r) t < m → m < max (2^r) t → 2 ≤ |2^r-t|) ∧
    (∃ p k m r t : ℕ,
      p.Prime ∧ p % 4 = 1 ∧ k % 4 = 1 ∧
      2 ≤ r ∧ t % 2 = 1 ∧ m % 2 = 1 ∧ p.Coprime m ∧
      m^2 = p^k + 2^r*t ∧ 2^r < m ∧ m < t ∧ p^k < m ∧ 2 < t - 2^r) := by
  sorry

end OMA.S_mse_4269988