import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.Interval.Finset.Nat

/-!
# OEIS A402275: large spans in maximal clusters with prime gaps at most ten

Source: https://oeis.org/A402275
Sequence: Jwalin Bhatt.

The Hardy–Littlewood prediction recorded in the entry is that infinitely
many maximal clusters have span greater than the first cluster's span, 111.
Index primes from zero. A cluster runs from prime index i through j, with
no gap exceeding 10 inside. A gap greater than 10 follows j and also
precedes i when i is positive. Singleton clusters are allowed.
-/

namespace OMA.S_oeis_a402275

noncomputable def primeAt (i : ℕ) : ℕ := Nat.nth Nat.Prime i

noncomputable def gap (i : ℕ) : ℕ := primeAt (i + 1) - primeAt i

def IsCluster (i j : ℕ) : Prop :=
  i ≤ j ∧ (i = 0 ∨ 10 < gap (i - 1)) ∧
    (∀ k ∈ Finset.Ico i j, gap k ≤ 10) ∧ 10 < gap j

theorem main :
    ∀ B : ℕ, ∃ i j : ℕ, B < i ∧ IsCluster i j ∧ 111 < primeAt j - primeAt i := by
  sorry

end OMA.S_oeis_a402275
