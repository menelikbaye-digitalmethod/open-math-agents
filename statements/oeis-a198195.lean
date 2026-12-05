import Mathlib

namespace OMA.S_oeis_a198195

/-- The open interval between the `n`-fold multiples of a prime `p` and
its successor prime contains exactly five primes. -/
def HasFiveInScaledGap (n p : ℕ) : Prop :=
  p.Prime ∧ ∃ q : ℕ, q.Prime ∧ p < q ∧
    (∀ r : ℕ, p < r → r < q → ¬ r.Prime) ∧
    {r : ℕ | r.Prime ∧ n * p < r ∧ r < n * q}.ncard = 5

/-- The conjecture in A198195, conditional on the infinitude of twin primes.
The twentieth term has index 21 because the sequence starts at index 2.
Source: https://oeis.org/A198195 -/
theorem main :
    Set.Infinite {p : ℕ | p.Prime ∧ (p + 2).Prime} →
      ∀ n p : ℕ, 21 ≤ n → IsLeast {q : ℕ | HasFiveInScaledGap n q} p →
        p = 2 ∨ (p + 2).Prime := by
  sorry

end OMA.S_oeis_a198195
