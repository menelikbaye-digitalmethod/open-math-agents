import Mathlib

open Finset

namespace OMA.S_oeis_a260408

/-- A008472 and A069359 respectively, summed over distinct prime factors. -/
def primeSum (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, p

def inverseSum (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, n / p

/-- The pairs listed in A260310, using the exclusion of individually
balanced pairs in the entry's enumeration program. A260408 and A260409
are the first and second coordinates, respectively. -/
def ListedPair (x y : ℕ) : Prop :=
  1 < x ∧ x < y ∧ primeSum x + primeSum y = inverseSum x + inverseSum y ∧
    primeSum y ≠ inverseSum y

theorem main : ∀ x y : ℕ, ListedPair x y → (x.Prime ↔ ¬ y.Prime) := by
  sorry

end OMA.S_oeis_a260408
