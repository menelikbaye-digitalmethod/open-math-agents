import Mathlib

/-!
# A275169: Positive integers not in the form x^3 + 2*y^2 + z^2 with x,y,z nonnegative integers.

Source: https://oeis.org/A275169
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A275169 (Zhi-Wei Sun, Jul 18 2016): Conjecture: The
sequence has totally 174 terms as listed in the b-file the largest of which is 375565.

Conventions:
* The sequence has offset 1 (data 15, 21, 47, 53, 79, 85, 92, 111, 117, 120, 181, 183, ...).
* The set of terms is `S`; `has totally 174 terms` is `Set.ncard S = 174`, and `the largest of
  which is 375565` says that 375565 is a term and every term is at most 375565.
-/

namespace OMA.S_oeis_a275169

/-- The set of terms of A275169. -/
def S : Set ℕ := {n : ℕ | 0 < n ∧ ¬ ∃ x y z : ℕ, n = x ^ 3 + 2 * y ^ 2 + z ^ 2}

/-- The conjecture recorded in A275169. -/
theorem main : Set.ncard S = 174 ∧ 375565 ∈ S ∧ ∀ n ∈ S, n ≤ 375565 := by
  sorry

end OMA.S_oeis_a275169
