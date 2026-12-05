import Mathlib

open scoped BigOperators

namespace OMA.S_oeis_a331625

/-- A037019. Assign the prime factors of `n`, in descending order and
with multiplicity, to consecutive prime bases beginning with 2. -/
noncomputable def standardCandidate (n : ℕ) : ℕ :=
  let factors := n.primeFactorsList.reverse
  ∏ i : Fin factors.length, (Nat.nth Nat.Prime i) ^ (factors.get i - 1)

/-- An exceptional divisor count has a witness smaller than A037019. -/
def Exceptional (n : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m.divisors.card = n ∧ m < standardCandidate n

/-- The conjecture in A331625 that arbitrarily long runs of exceptional
divisor counts occur infinitely often.
Source: https://oeis.org/A331625 -/
theorem main :
    ∀ p : ℕ, 0 < p → Set.Infinite {k : ℕ | ∀ i < p, Exceptional (k + i)} := by
  sorry

end OMA.S_oeis_a331625
