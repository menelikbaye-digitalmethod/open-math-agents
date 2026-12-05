import Mathlib

open Set Real

namespace OMA.S_mo_446657

/-- Coordinate offset of a constant angular speed subdivision of the arc obtained
by projecting a line segment of half-width one at distance R from the origin. -/
noncomputable def offset (R s : ℝ) : ℝ :=
  R * tan (s * arctan (1 / R))

noncomputable def edge (s : ℝ) : ℝ := offset (sqrt 2) s

/- A straight great-circle grid on the cube face x=1 cannot simultaneously have
equal angular spacings in both directions. The row at height z has offset at
distance sqrt(1+z²), while the fixed y coordinate of a column is an edge offset. -/
theorem main :
    (∀ R r s : ℝ, 0 < r → r < R → s ∈ Ioo (0 : ℝ) 1 →
      offset r s < offset R s) ∧
    (∀ s t : ℝ, s ∈ Ioo (0 : ℝ) 1 → t ∈ Ioo (-1 : ℝ) 1 →
      ¬ ∃ y z : ℝ, y = edge s ∧ z = edge t ∧
        y = offset (sqrt (1+z^2)) s ∧ z = offset (sqrt (1+y^2)) t) := by
  sorry

end OMA.S_mo_446657
