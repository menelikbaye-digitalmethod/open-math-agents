import Mathlib

namespace OMA.S_oeis_a260409

def primeSum (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, p

def quotientSum (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, n / p

/-- The pairs in A260310, with the larger member indexing their order.
The enumeration excludes pairs in which the two sums already balance individually. -/
def listedPair (x y : ℕ) : Prop :=
  2 ≤ x ∧ x < y ∧
  primeSum x + primeSum y = quotientSum x + quotientSum y ∧
  primeSum y ≠ quotientSum y

theorem main :
    ∀ x y : ℕ, listedPair x y → (¬ y.Prime ↔ x.Prime) := by
  sorry

end OMA.S_oeis_a260409
