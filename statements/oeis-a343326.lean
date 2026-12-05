import Mathlib

/-!
# A343326: Number of ways to write n as the integral part of (a^3+b^3)/2 + (c^3+d^3)/6, where a,b,c,d are nonnegative integers with a >= max{b,1} and c >= max{d,1}.

Source: https://oeis.org/A343326
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A343326 (Zhi-Wei Sun, Apr 11 2021): Conjecture: a(n) >
0 for any nonnegative integer n.

Conventions:
* The sequence has offset 0 (data 2, 3, 3, 2, 4, 7, 4, 1, 4, 6, 3, 4, ...).
* The integral part of (a^3+b^3)/2 + (c^3+d^3)/6 = (3*(a^3+b^3) + c^3+d^3)/6 is the natural-number
  (floor) division `(3 * (a^3 + b^3) + (c^3 + d^3)) / 6`. a(n) > 0 says that nonnegative integers
  a, b, c, d with a >= max{b,1}, c >= max{d,1} and this integral part equal to n exist.
-/

namespace OMA.S_oeis_a343326

/-- The conjecture recorded in A343326. -/
theorem main : ∀ n : ℕ, ∃ a b c d : ℕ, max b 1 ≤ a ∧ max d 1 ≤ c ∧
    (3 * (a ^ 3 + b ^ 3) + (c ^ 3 + d ^ 3)) / 6 = n := by
  sorry

end OMA.S_oeis_a343326
