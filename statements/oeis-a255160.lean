import Mathlib

/-!
# A255160: Least positive integer m with A254885(m) = n.

Source: https://oeis.org/A255160
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A255160 (Zhi-Wei Sun, Feb 15 2015), first sentence:
Conjecture: a(n) exists for any n > 0.

Conventions:
* The sequence has offset 1 (data 1, 3, 10, 11, 19, 35, 55, 46, 71, 136, 86, 131, ...).
* r m is A254885(m): the number of triples (x, y, t) with 0 <= x <= y and t > 0 such that m = x^2
  + y^2 + t*(t+1)/2 (the two squares are unordered, as in the Mathematica program, and t*(t+1)/2
  is a positive triangular number); all three values are at most m, so they range over
  `Finset.range (m + 1)`.
* `a(n) exists` says that some positive integer m has r m = n. Only the first sentence is
  formalized.
-/

namespace OMA.S_oeis_a255160

/-- A254885(m): ways to write m as x^2 + y^2 + t*(t+1)/2 with 0 <= x <= y and t > 0. -/
def r (m : ℕ) : ℕ :=
  ((Finset.range (m + 1) ×ˢ Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
    (fun p => p.1 ≤ p.2.1 ∧ 0 < p.2.2 ∧ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 * (p.2.2 + 1) / 2 = m)).card

/-- The conjecture recorded in A255160. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ m : ℕ, 0 < m ∧ r m = n := by
  sorry

end OMA.S_oeis_a255160
