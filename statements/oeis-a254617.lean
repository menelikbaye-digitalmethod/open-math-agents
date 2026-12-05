import Mathlib

/-!
# A254617: Least positive integer m such that A254574(m) = n.

Source: https://oeis.org/A254617
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A254617 (Zhi-Wei Sun, Feb 03 2015), first sentence of
part (i): Conjecture: (i) a(n) exists for any n > 0.

Conventions:
* The sequence has offset 1 (data 49, 1, 3, 20, 8, 15, 30, 22, 58, 48, 93, 78, ...).
* r m is A254574(m): the number of triples (x, y, z) of nonnegative integers with m = x*(x+1)/2 +
  y*(3*y+1)/2 + z*(3*z-1)/2; each of x, y, z is at most m, so they range over `Finset.range (m +
  1)` (3*z - 1 is truncated only for z = 0, where the product is 0 anyway).
* `a(n) exists` says that some positive integer m has r m = n. Only the first sentence of part (i)
  is formalized (the asymptotic main term and part (ii) are separate claims).
-/

namespace OMA.S_oeis_a254617

/-- A254574(m): ways to write m as x*(x+1)/2 + y*(3*y+1)/2 + z*(3*z-1)/2 with x, y, z >= 0. -/
def r (m : ℕ) : ℕ :=
  ((Finset.range (m + 1) ×ˢ Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
    (fun p => p.1 * (p.1 + 1) / 2 + p.2.1 * (3 * p.2.1 + 1) / 2 +
      p.2.2 * (3 * p.2.2 - 1) / 2 = m)).card

/-- The conjecture recorded in A254617. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ m : ℕ, 0 < m ∧ r m = n := by
  sorry

end OMA.S_oeis_a254617
