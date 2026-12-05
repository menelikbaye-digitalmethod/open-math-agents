import Mathlib
/-! # How to bulge out the curved edges of the stereographic tesseract?
https://mathoverflow.net/questions/455514

Sweep spherical balls of fixed angular radius along the spherical edge. In the chart
away from the north pole, each ball not meeting the pole is an ordinary solid ball
with a shifted center. The last formula gives its radius in terms of the norm of
the projected spine point.
-/
namespace OMA.S_mo_455514
open Real
abbrev V := EuclideanSpace ℝ (Fin 3)
noncomputable def invX (y : V) := (2 / (1 + ‖y‖^2) : ℝ) • y
noncomputable def invW (y : V) := (‖y‖^2 - 1) / (1 + ‖y‖^2)
noncomputable def proj (x : V) (w : ℝ) := (1 / (1-w)) • x
open scoped RealInnerProductSpace
theorem main : ∀ (x : V) (w r : ℝ), ‖x‖^2 + w^2 = 1 → 0 < r → r < π → w < cos r →
  {y : V | cos r ≤ (inner ℝ x (invX y)) + w * invW y} =
    Metric.closedBall ((1 / (cos r-w)) • x) (sin r / (cos r-w)) ∧
  sin r / (cos r-w) = sin r * (1 + ‖proj x w‖^2) /
    (2 - (1-cos r)*(1 + ‖proj x w‖^2)) := by sorry
end OMA.S_mo_455514
