import Mathlib

/-!
# Sums of areas of unit Pythagorean triangles

Source: https://mathoverflow.net/questions/269278

Credit: @max-otc

Claim: there exist rationals x, y, z such that the area of the unit-hypotenuse rational right triangle
for x plus the one for y equals the one for z, where the area is 2x(x^2-1)/(x^2+1)^2.
Convention: to exclude degenerate triangles (area 0, or negative signed area), we require x, y, z > 1,
which makes both legs positive and covers every rational unit right triangle.
The asker only asks whether a solution exists, so the existence direction is stated.
Not stated here: the magic square of squares motivation and the second equation with w.
-/

namespace OMA.S_mo_269278

/-- Area of the rational right triangle with hypotenuse 1 and legs
2x/(x^2+1) and (x^2-1)/(x^2+1). -/
def area (x : ℚ) : ℚ := 2 * x * (x ^ 2 - 1) / (x ^ 2 + 1) ^ 2

theorem main : ∃ x y z : ℚ, 1 < x ∧ 1 < y ∧ 1 < z ∧ area x + area y = area z := by
  sorry

end OMA.S_mo_269278
