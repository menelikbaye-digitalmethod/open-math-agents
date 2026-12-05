import Mathlib

/-!
# A306690: Number of ways to write n as u^4 + (v*(v+1)/2)^2 + (x*(3x+1)/2)^2 + (y*(5y+1)/2)^2 + (z*(9z+1)/2)^2, where u and v are nonnegative integers and x,y,z are integers.

Source: https://oeis.org/A306690
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A306690 (Zhi-Wei Sun, Mar 05 2019), Conjecture 1:
Conjecture 1: a(n) > 0 for any nonnegative integer n.

Conventions:
* The sequence has offset 0 (data 1, 3, 3, 1, 2, 5, 4, 1, 1, 4, 6, 4, ...).
* a(n) > 0 says that n = u^4 + (v(v+1)/2)^2 + (x(3x+1)/2)^2 + (y(5y+1)/2)^2 + (z(9z+1)/2)^2 for
  some nonnegative integers u, v and integers x, y, z; the equation is stated in `ℤ` and the
  divisions by 2 are exact.
-/

namespace OMA.S_oeis_a306690

/-- The conjecture recorded in A306690. -/
theorem main : ∀ n : ℕ, ∃ (u v : ℕ) (x y z : ℤ), (n : ℤ) = (u : ℤ) ^ 4 + ((v : ℤ) * (v + 1) / 2) ^ 2 +
    (x * (3 * x + 1) / 2) ^ 2 + (y * (5 * y + 1) / 2) ^ 2 + (z * (9 * z + 1) / 2) ^ 2 := by
  sorry

end OMA.S_oeis_a306690
