import Mathlib

/-!
# A273927: Absolute difference between A000290(n) and the nearest term of A000578.

Source: https://oeis.org/A273927
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A273927 (Felix Fröhlich, Jun 04 2016): Marshall Hall,
Jr. conjectured that there exists a constant c > 0 such that for any integers x and y with y^2 !=
x^3 the relation abs(y^2 - x^3) > c*sqrt(abs(x)) holds.

Conventions:
* The sequence has offset 1 (data 1, 3, 1, 8, 2, 9, 15, 37, 17, 25, 4, 19, ...).
* x and y range over `ℤ`; the inequality is stated in `ℝ` with `Real.sqrt` and absolute values.
-/

namespace OMA.S_oeis_a273927

/-- The conjecture recorded in A273927. -/
theorem main : ∃ c : ℝ, 0 < c ∧ ∀ x y : ℤ, y ^ 2 ≠ x ^ 3 →
    c * Real.sqrt (|(x : ℝ)|) < |((y : ℝ) ^ 2 - (x : ℝ) ^ 3)| := by
  sorry

end OMA.S_oeis_a273927
