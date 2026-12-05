import Mathlib

/-!
# Hilbert-Schmidt measure of the ordered 3-simplex

Source: https://mathoverflow.net/questions/342446
Credit: @zarnab222-dev

The source orders the four points of the 3-simplex as l1 >= l2 >= l3 >= l4 >= 0 with
l1 + l2 + l3 + l4 = 1 (the subsection L) and states that the integral over L of the
Hilbert-Schmidt measure prod_{j<k} (l_j - l_k)^2 equals 1/9081072000.
Here a point of L is described by its last three coordinates p = (l4, l3, l2) in R^3, with
l1 = 1 - l2 - l3 - l4, and the integral is taken against Lebesgue measure on R^3
(any three of the four coordinates give the same measure on the simplex).
-/

namespace OMA.S_mo_342446

open MeasureTheory

/-- The Hilbert-Schmidt density: the squared Vandermonde of the four eigenvalues. -/
noncomputable def hsMeasure (l1 l2 l3 l4 : ℝ) : ℝ :=
  ((l1 - l2) * (l1 - l3) * (l1 - l4) * (l2 - l3) * (l2 - l4) * (l3 - l4)) ^ 2

/-- The ordered region L in the coordinates p = (l4, l3, l2), where l1 = 1 - l2 - l3 - l4:
`0 <= l4 <= l3 <= l2 <= l1`. -/
def orderedRegion : Set (ℝ × ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2 ∧ p.2.2 ≤ 1 - p.2.2 - p.2.1 - p.1}

theorem main :
    ∫ p in orderedRegion, hsMeasure (1 - p.2.2 - p.2.1 - p.1) p.2.2 p.2.1 p.1 =
      1 / 9081072000 := by
  sorry

end OMA.S_mo_342446
