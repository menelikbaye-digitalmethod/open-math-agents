import Mathlib

/-!
# Taking powers of polytopes

Source: https://mathoverflow.net/questions/252461
Credit: @marcusbuffett
-/

namespace OMA.S_mo_252461

open scoped BigOperators

open Set

/-- Four linear pieces wind the two outer edges of the first-quadrant
square around the four sides of the centered square. -/
noncomputable def squarePower (p : ℝ × ℝ) : ℝ × ℝ :=
  let x := p.1
  let y := p.2
  if y ≤ x then
    if 2 * y ≤ x then (x, 4 * y - x) else (3 * x - 4 * y, x)
  else
    if y ≤ 2 * x then (-y, 4 * x - 3 * y) else (y - 4 * x, -y)

/-- A piecewise-linear analogue of the sector-to-disk map in the question.
It maps the origin to the origin and identifies the two radial edges. -/
theorem main :
    let S : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
    let T : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1) 1
    ContinuousOn squarePower S ∧ squarePower '' S = T ∧
      squarePower (0, 0) = (0, 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, squarePower (t, 0) = squarePower (0, t) := by
  sorry

end OMA.S_mo_252461
