import Mathlib

namespace OMA.S_arxiv_2609_02346

/-- The prime numbers are unbounded: above every natural number there is a prime. -/
def UnboundedPrimes : Prop :=
  ∀ n : ℕ, ∃ p : ℕ, n < p ∧ Nat.Prime p

theorem main : UnboundedPrimes := by sorry

end OMA.S_arxiv_2609_02346
