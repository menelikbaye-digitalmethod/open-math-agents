import Mathlib

/-!
# OEIS A229461: no convex pentagon from k congruent equilateral triangles

Source: https://oeis.org/A229461
Credit: @max-otc

Claim (conjecture): the positive integers k for which no convex pentagon can be decomposed into k
pairwise congruent equilateral triangles are exactly the 59 listed numbers.
Convention: k starts at 1. The geometric condition is encoded by the equivalent arithmetic form given
in the OEIS comments: k is not of the form x^2 - y^2 - z^2 with x, y, z ≥ 1 and x > y + z
(written as x^2 = k + y^2 + z^2 to avoid truncated subtraction in ℕ).
Not stated here: the geometric definition of decomposition is not formalized directly.
-/

namespace OMA.S_oeis_a229461

/-- k is not expressible as x^2 - y^2 - z^2 with x, y, z ≥ 1 and x > y + z. -/
def NoPentagon (k : ℕ) : Prop :=
  ¬ ∃ x y z : ℕ, 1 ≤ y ∧ 1 ≤ z ∧ y + z < x ∧ x ^ 2 = k + y ^ 2 + z ^ 2

theorem main :
    {k : ℕ | 1 ≤ k ∧ NoPentagon k} =
      ((({1,2,3,4,5,6,8,9,10,12,13,16,18,21,22,24,25,30,33,37,40,42,45,48,57,58,70,72,78,85,88,93,102,105,120,130,133,165,168,177,190,210,232,253,273,280,312,330,345,357,385,408,462,520,760,840,1320,1365,1848} : Finset ℕ)) : Set ℕ) := by
  sorry

end OMA.S_oeis_a229461
