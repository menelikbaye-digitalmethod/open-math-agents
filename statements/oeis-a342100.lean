import Mathlib

/-!
# A342100: abundant numbers at which the abundant-number density ratio reaches a record

Source: https://oeis.org/A342100
Credit: @max-otc

Conjecture: a(115) = 7254 is the final term of A342100. Here rho(k) is the number of abundant numbers in 1..k divided by k. The terms are the abundant k with rho(j) < rho(k) for all 1 ≤ j < k.
Conventions: the offset is 1, the set of terms is `records`, and rho is computed in ℚ. The claim is that 7254 is a term, every term is at most 7254, and there are exactly 115 terms.
-/

namespace OMA.S_oeis_a342100

/-- n is abundant: the sum of its proper divisors exceeds n. -/
def IsAbundant (n : ℕ) : Prop := n < ∑ i ∈ Nat.properDivisors n, i

instance : DecidablePred IsAbundant := fun n => by unfold IsAbundant; infer_instance

/-- rho k = (number of abundant numbers in 1..k) / k. -/
def rho (k : ℕ) : ℚ :=
  (((Finset.Icc 1 k).filter IsAbundant).card : ℚ) / k

/-- The terms of A342100: abundant k whose ratio rho exceeds rho j for every 1 ≤ j < k. -/
def records : Set ℕ :=
  {k | IsAbundant k ∧ ∀ j, 1 ≤ j → j < k → rho j < rho k}

theorem main : 7254 ∈ records ∧ (∀ k ∈ records, k ≤ 7254) ∧ records.ncard = 115 := by
  sorry

end OMA.S_oeis_a342100
