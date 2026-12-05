import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.Interval.Finset.Nat

/-!
# OEIS A400690: exceeding the initial span with prime gaps at most eight

Source: https://oeis.org/A400690
Sequence: Jwalin Bhatt.

The entry asks whether a later maximal cluster exceeds the initial span
of 111. Index primes from zero. A later cluster has a positive starting
index, with gaps at most eight from its first prime through its last.
The adjacent gaps on both sides must exceed eight.
-/

namespace OMA.S_oeis_a400690

noncomputable def primeAt (i : ℕ) : ℕ := Nat.nth Nat.Prime i

noncomputable def gap (i : ℕ) : ℕ := primeAt (i + 1) - primeAt i

def IsLaterCluster (i j : ℕ) : Prop :=
  0 < i ∧ i ≤ j ∧ 8 < gap (i - 1) ∧
    (∀ k ∈ Finset.Ico i j, gap k ≤ 8) ∧ 8 < gap j

theorem main :
    ∃ i j : ℕ, IsLaterCluster i j ∧ 111 < primeAt j - primeAt i := by
  sorry

end OMA.S_oeis_a400690
