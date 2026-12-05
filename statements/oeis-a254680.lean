import Mathlib

/-!
# A254680: Least positive integer m with A254661(m) = n.

Source: https://oeis.org/A254680
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A254680 (Zhi-Wei Sun, Feb 05 2015), first sentence:
Conjecture: a(n) exists for any n > 0.

Conventions:
* The sequence has offset 1 (data 1, 3, 7, 17, 21, 51, 66, 72, 157, 147, 121, 136, ...).
* r m is A254661(m): the number of triples (x, y, z) of nonnegative integers with m = x*(x+1)/2 +
  (2*y)^2 + z*(3*z+1)/2 (a triangular number, an even square and a second pentagonal number); each
  of x, y, z is at most m, so they range over `Finset.range (m + 1)`.
* `a(n) exists` says that some positive integer m has r m = n. Only the first sentence is
  formalized.
-/

namespace OMA.S_oeis_a254680

/-- A254661(m): ways to write m as x*(x+1)/2 + (2*y)^2 + z*(3*z+1)/2 with x, y, z >= 0. -/
def r (m : ℕ) : ℕ :=
  ((Finset.range (m + 1) ×ˢ Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
    (fun p => p.1 * (p.1 + 1) / 2 + (2 * p.2.1) ^ 2 + p.2.2 * (3 * p.2.2 + 1) / 2 = m)).card

/-- The conjecture recorded in A254680. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ m : ℕ, 0 < m ∧ r m = n := by
  sorry

end OMA.S_oeis_a254680
