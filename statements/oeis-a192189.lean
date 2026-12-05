import Mathlib

namespace OMA.S_oeis_a192189

/-- The arithmetic derivative of a product of two primes is their sum,
including when the two primes coincide. -/
def SemiprimeDerivative (x y : ℕ) : Prop :=
  ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ x = p * r ∧ y = p + r

/-- For every sufficiently large upper twin prime `q`, there is an
increasing chain of semiprimes starting at `2 * (q - 2)`, with each term
after the first having the preceding term as its arithmetic derivative.
The first term already has decreasing derivative sequence through `q, 1, 0`.
Source: https://oeis.org/A192189 -/
theorem main :
    ∃ Q : ℕ, ∀ q ≥ Q, q.Prime → (q - 2).Prime →
      ∃ s : ℕ → ℕ, StrictMono s ∧ s 0 = 2 * (q - 2) ∧
        ∀ i, SemiprimeDerivative (s (i + 1)) (s i) := by
  sorry

end OMA.S_oeis_a192189
