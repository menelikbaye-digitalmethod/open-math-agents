import Mathlib

/-!
# A350857: Number of ways to write n as 2*w^4 + x^4 + y^2 + z^2, where w,x,y,z are nonnegative integers with w or x a square.

Source: https://oeis.org/A350857
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A350857 (Zhi-Wei Sun, Jan 19 2022), Conjecture 1:
Conjecture 1: a(n) > 0 except for n = 95, 255.

Conventions:
* The sequence has offset 0 (data 1, 2, 3, 3, 3, 3, 2, 2, 2, 2, 3, 3, ...).
* a(n) > 0 says that n = 2*w^4 + x^4 + y^2 + z^2 for some natural numbers w, x, y, z with w or x a
  square (`IsSquare`). `Except for n = 95, 255` is rendered as an equivalence: a representation
  exists if and only if n is neither 95 nor 255.
-/

namespace OMA.S_oeis_a350857

/-- The conjecture recorded in A350857. -/
theorem main : ∀ n : ℕ, (∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ n = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2) ↔
    (n ≠ 95 ∧ n ≠ 255) := by
  sorry

end OMA.S_oeis_a350857
