import Mathlib

/-!
# A349956: Number of ways to write n as x^2 + 2*y^2 + (z^4 + 4*w^4)/5 with x,y,z,w nonnegative integers.

Source: https://oeis.org/A349956
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A349956 (Zhi-Wei Sun, Dec 06 2021): Conjecture: If m is
5 or 65 or 85, then each n = 0,1,2,... can be written as x^2 + 2*y^2 + (z^4 + 4*w^4)/m with
x,y,z,w nonnegative integers.

Conventions:
* The sequence has offset 0 (data 1, 2, 2, 2, 3, 2, 2, 2, 2, 3, 3, 1, ...).
* The equation n = x^2 + 2*y^2 + (z^4 + 4*w^4)/m is multiplied by m to avoid the division: m*n =
  m*(x^2 + 2*y^2) + z^4 + 4*w^4 (in particular (z^4 + 4*w^4)/m is an integer). The terms of the
  sequence count the representations for m = 5.
-/

namespace OMA.S_oeis_a349956

/-- The conjecture recorded in A349956. -/
theorem main : ∀ m : ℕ, (m = 5 ∨ m = 65 ∨ m = 85) → ∀ n : ℕ, ∃ x y z w : ℕ,
    m * n = m * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 := by
  sorry

end OMA.S_oeis_a349956
