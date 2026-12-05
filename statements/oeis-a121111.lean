import Mathlib

/-!
# A121111: Trajectory of 277777788888899 under 'x -> product of digits of x' map.

Source: https://oeis.org/A121111
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A121111 (N. J. A. Sloane, Aug 12 2006), second sentence
of the comment: It is conjectured that no number has persistence greater than 11.

Conventions:
* The sequence has offset 1 (data 277777788888899, 4996238671872, 438939648, 4478976, 338688,
  27648, 2688, 768, 336, 54, 20, 0, ...).
* The map x -> product of digits of x is `dp x = (Nat.digits 10 x).prod` (base 10; dp 0 = 1, the
  empty product, which is irrelevant because 0 is already a single digit). The persistence of n is
  the number of applications of dp needed to reach a single-digit number; once a value is below 10
  it stays below 10, so `persistence <= 11` says that the 11-th iterate `dp^[11] n` is less than
  10.
-/

namespace OMA.S_oeis_a121111

/-- The product of the base-10 digits of x. -/
def dp (x : ℕ) : ℕ := (Nat.digits 10 x).prod

/-- The conjecture recorded in A121111. -/
theorem main : ∀ n : ℕ, dp^[11] n < 10 := by
  sorry

end OMA.S_oeis_a121111
