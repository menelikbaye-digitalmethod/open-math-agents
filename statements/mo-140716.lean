import Mathlib

/-!
# Infinitely many primitive solutions of a^5 + 2b^5 = c^5 + 2d^5

Source: https://mathoverflow.net/questions/140716
Credit: @jarrettbranch

For `a^k + m b^k = c^k + m d^k` it is easy to produce infinitely many primitive solutions
(`gcd(a,b,c,d) = 1`) for `k = 2, 3, 4`. The question asks about `k > 4`, in particular for
`a^5 + 2b^5 = c^5 + 2d^5`, with the known solution `(a,b,c,d) = (1355, 526, 1685, -1349)`: *Can we
use this initial solution to find an infinite more primitive ones?*

Conventions:
* Unknowns are integers; a solution is non-trivial when `(a, b) ≠ (c, d)` and primitive when
  `gcd(a, b, c, d) = 1`.
* `main` states that there are infinitely many primitive non-trivial solutions (the substance of the
  question, independent of the method).
-/

namespace OMA.S_mo_140716

/-- The primitive non-trivial solutions of `a^5 + 2b^5 = c^5 + 2d^5`. -/
def solutions : Set (ℤ × ℤ × ℤ × ℤ) :=
  {t | t.1 ^ 5 + 2 * t.2.1 ^ 5 = t.2.2.1 ^ 5 + 2 * t.2.2.2 ^ 5 ∧ (t.1, t.2.1) ≠ (t.2.2.1, t.2.2.2) ∧
    Int.gcd (Int.gcd t.1 t.2.1) (Int.gcd t.2.2.1 t.2.2.2) = 1}

/-- The question of mo-140716, in the affirmative. -/
theorem main : solutions.Infinite := by
  sorry

end OMA.S_mo_140716
