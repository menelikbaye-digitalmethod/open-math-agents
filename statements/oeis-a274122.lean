import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# A274122: Infinitely many ties in counts of prime gaps of 2 and 4

Source: https://oeis.org/A274122 (David A. Corneth)
Credit: @Alienchisel

Count gaps of each size by the primes at which they start. The count
through a prime p includes the gap from p to the next prime. The
conjecture concerns ties that occur at a gap of size 2 or 4.
-/

namespace OMA.S_oeis_a274122

/-- The distance from p to the least prime strictly greater than p. -/
noncomputable def nextPrimeGap (p : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (p + 1)) - p

/-- The number of gaps of size g starting at primes from 3 through p. -/
noncomputable def gapCount (g p : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 3 p).filter fun q => q.Prime ∧ nextPrimeGap q = g).card

theorem main : Set.Infinite {p : ℕ |
    3 ≤ p ∧ p.Prime ∧ (nextPrimeGap p = 2 ∨ nextPrimeGap p = 4) ∧
      gapCount 2 p = gapCount 4 p} := by
  sorry

end OMA.S_oeis_a274122
