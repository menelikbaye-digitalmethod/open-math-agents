import Mathlib

/-!
# A301479: Positive integers m such that m^3 cannot be written in the form x^2 + 2*y^2 + 3*2^z with x,y,z nonnegative integers.

Source: https://oeis.org/A301479
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A301479 (Zhi-Wei Sun, Mar 22 2018): It seems that this
sequence has infinitely many terms.

Conventions:
* The sequence has offset 1 (data 1, 53, 69, 71, 77, 87, 101, 103, 106, 117, 127, 133, ...).
* x, y, z range over the natural numbers (nonnegative integers).
* `This sequence has infinitely many terms` is rendered as `Set.Infinite` of the set of all
  natural numbers with the defining property of the OEIS name (predicate `T`).
-/

namespace OMA.S_oeis_a301479

/-- m is a term of A301479. -/
def T (m : ℕ) : Prop :=
  0 < m ∧ ¬ ∃ x y z : ℕ, m ^ 3 = x ^ 2 + 2 * y ^ 2 + 3 * 2 ^ z

/-- The conjecture recorded in A301479. -/
theorem main : Set.Infinite {m : ℕ | T m} := by
  sorry

end OMA.S_oeis_a301479
