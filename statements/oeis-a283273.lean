import Mathlib

/-!
# A283273: Number of ways to write n as x^2 + y^2 + z^2 with x,y integers and z a nonnegative integer such that x + 2*y + 3*z is a square or twice a square.

Source: https://oeis.org/A283273
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A283273 (Zhi-Wei Sun, Mar 04 2017), part (i): (i) For
any nonnegative integer n not of the form 4^k*(8*m+7) (k,m = 0,1,2,...), we have a(n) > 0.

Conventions:
* The sequence has offset 0 (data 1, 2, 4, 3, 2, 6, 3, 0, 4, 6, 4, 5, ...).
* a(n) > 0 says that n = x^2 + y^2 + z^2 with x, y integers and z a nonnegative integer such that
  x + 2*y + 3*z is a square t^2 or twice a square 2*t^2 (t an integer); the equations are stated
  in `ℤ`.
-/

namespace OMA.S_oeis_a283273

/-- The conjecture recorded in A283273. -/
theorem main : ∀ n : ℕ, (¬ ∃ k m : ℕ, n = 4 ^ k * (8 * m + 7)) → ∃ (x y : ℤ) (z : ℕ),
    (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧
    ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 := by
  sorry

end OMA.S_oeis_a283273
