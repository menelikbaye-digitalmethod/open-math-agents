import Mathlib

/-!
# A337143: Numbers k for which there are only 3 bases b (2, k+1 and another one) in which the digits of k contain the digit b-1.

Source: https://oeis.org/A337143
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A337143 (François Marques, Sep 14 2020): Conjecture:
this sequence is finite and full.

Conventions:
* The sequence has offset 1 (data 5, 6, 8, 9, 12, 16, 18, 28, 37, 81, 85, 88, ...).
* k is a term when exactly three bases b >= 2 have the digit b - 1 among the base-b digits of k
  (`Nat.digits b k`); 2 and k + 1 are always such bases. The set of such bases is finite and
  `Set.ncard` is its number of elements.
* `Finite and full` says that the 25 terms listed in the entry are all the terms: the set of all
  terms is exactly the set of these numbers.
-/

namespace OMA.S_oeis_a337143

/-- The conjecture recorded in A337143. -/
theorem main : {k : ℕ | 0 < k ∧ Set.ncard {b : ℕ | 2 ≤ b ∧ b - 1 ∈ Nat.digits b k} = 3} =
    ({5, 6, 8, 9, 12, 16, 18, 28, 37, 81, 85, 88, 130, 150, 262, 810, 1030, 1032, 4132,
    9828, 9832, 10662, 10666, 562576, 562578} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a337143
