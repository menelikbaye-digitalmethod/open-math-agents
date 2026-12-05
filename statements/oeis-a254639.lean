import Mathlib

/-!
# A254639: Least positive integer m such that A254631(m) = n.

Source: https://oeis.org/A254639
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A254639 (Zhi-Wei Sun, Feb 04 2015), first sentence:
Conjecture: a(n) exists for any n > 0.

Conventions:
* The sequence has offset 1 (data 2, 1, 6, 16, 27, 62, 71, 92, 122, 161, 176, 216, ...).
* r m is A254631(m): the number of triples (x, y, z) of nonnegative integers with m = x*(x+1)/2 +
  y*(3*y+2) + z*(3*z-2); each value is at most m, so they range over `Finset.range (m + 1)`
  (z*(3*z-2) is never truncated in ℕ: it is 0 for z = 0).
* `a(n) exists` says that some positive integer m has r m = n. Only the first sentence is
  formalized.
-/

namespace OMA.S_oeis_a254639

/-- A254631(m): ways to write m as x*(x+1)/2 + y*(3*y+2) + z*(3*z-2) with x, y, z >= 0. -/
def r (m : ℕ) : ℕ :=
  ((Finset.range (m + 1) ×ˢ Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
    (fun p => p.1 * (p.1 + 1) / 2 + p.2.1 * (3 * p.2.1 + 2) + p.2.2 * (3 * p.2.2 - 2) = m)).card

/-- The conjecture recorded in A254639. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ m : ℕ, 0 < m ∧ r m = n := by
  sorry

end OMA.S_oeis_a254639
