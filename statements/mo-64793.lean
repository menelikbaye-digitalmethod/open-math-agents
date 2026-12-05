import Mathlib

namespace OMA.S_mo_64793

abbrev Ambient := ℝ × ℝ × ℝ × ℝ

/-- The compact intersection of the two quadrics `xy = 0` and
`x² + y² + w² + z² = 1` in coordinates `(x,y,w,z)`. -/
def X : Set Ambient :=
  {p | p.1 * p.2.1 = 0 ∧ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 = 1}

/-- Non-smooth values of projection to `z` for this reduced complete
intersection. The relative Jacobian has rows `(y,x,0)` and `(2x,2y,2w)`;
the rank is less than two exactly when all three displayed minors vanish. -/
def CriticalValues : Set ℝ :=
  {r | ∃ p ∈ X, p.2.2.2 = r ∧
    (2 * p.2.1 ^ 2 - 2 * p.1 ^ 2 = 0) ∧
    (2 * p.2.1 * p.2.2.1 = 0) ∧ (2 * p.1 * p.2.2.1 = 0)}

/-- Bounding the number of critical values of a map between varieties.
Source: https://mathoverflow.net/questions/64793

There is no finite bound depending only on the number of quadratic equations
and ambient dimension: even with compact `X`, two quadrics in four variables
can have a whole interval of non-smooth values for a coordinate projection. -/
theorem main : IsCompact X ∧ CriticalValues = Set.Icc (-1 : ℝ) 1 ∧ CriticalValues.Infinite := by
  sorry

end OMA.S_mo_64793
