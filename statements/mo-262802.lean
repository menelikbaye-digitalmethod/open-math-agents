import Mathlib

/-!
# An exponential Diophantine system

Source: https://mathoverflow.net/questions/262802
Credit: @jarrettbranch

The question considers the system `x^a + y^b = z^c`, `x + z = y`, `b + c = a` in positive integers
(motivated by `3^5 + 10^2 = 7^3`, `3 + 7 = 10`, `2 + 3 = 5`). The asker found only the solutions
`(x,y,z,a,b,c) = (1,3,2,3,1,2), (3,9,6,3,1,2), (3,10,7,5,2,3)` and asks: *Could there be more
solutions? I think not.*

Conventions:
* All six unknowns are positive integers ("non trivial (i.e. not containing any 0)").
* `main` states the asker's expectation: these three are all the solutions. A disproof would
  exhibit another solution.
-/

namespace OMA.S_mo_262802

/-- The solutions of the system in positive integers, as tuples `(x, y, z, a, b, c)`. -/
def solutions : Set (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  {t | let (x, y, z, a, b, c) := t
    0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
    x ^ a + y ^ b = z ^ c ∧ x + z = y ∧ b + c = a}

/-- The expected answer to mo-262802: the three known solutions are the only ones. -/
theorem main : solutions = {(1, 3, 2, 3, 1, 2), (3, 9, 6, 3, 1, 2), (3, 10, 7, 5, 2, 3)} := by
  sorry

end OMA.S_mo_262802
