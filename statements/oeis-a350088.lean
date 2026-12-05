import Mathlib

/-!
# A350088: Number of ways to write n as t^2 + w^4 + 2*x^4 + 4*y^4 + 8*z^4, where t is a positive integer, and w,x,y,z are nonnegative integers.

Source: https://oeis.org/A350088
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A350088 (Zhi-Wei Sun, Mar 26 2022): Conjecture: If
(a,b,c) is among the triples (2,3,4), (2,3,8), (2,4,6), (2,4,7), (2,4,8) and (2,4,11), then any
positive integer n can be written as t^2 + w^4 + a*x^4 + b*y^4 + c*z^4, where t is a positive
integer, and w,x,y,z are nonnegative integers.

Conventions:
* The sequence has offset 1 (data 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, ...).
* The six triples are a `Finset` of triples of natural numbers. The terms of the sequence count
  the representations for (a,b,c) = (2,4,8).
-/

namespace OMA.S_oeis_a350088

/-- The conjecture recorded in A350088. -/
theorem main : ∀ a b c : ℕ, (a, b, c) ∈ ({(2, 3, 4), (2, 3, 8), (2, 4, 6), (2, 4, 7), (2, 4, 8), (2, 4, 11)} :
      Finset (ℕ × ℕ × ℕ)) → ∀ n : ℕ, 0 < n → ∃ t w x y z : ℕ, 0 < t ∧
    n = t ^ 2 + w ^ 4 + a * x ^ 4 + b * y ^ 4 + c * z ^ 4 := by
  sorry

end OMA.S_oeis_a350088
