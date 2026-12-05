import Mathlib

/-!
# Regularity of spherical means at an interior point of a ball

Gilles Mordant, https://mathoverflow.net/questions/438284 (2023-01-11), asks
whether a smooth function on a compact domain with smooth boundary, extended by
zero, has a spherical mean of class C¹,α in its center for almost every radius.
We give a counterexample in dimension three with the constant function 1 on
the closed unit ball. We restrict the center to the axis `(s,0,0)`; failure of
differentiability along this line at an interior point rules out even C¹.

In spherical coordinates on the unit sphere, with axial coordinate `u` and
azimuth `φ`, the surface area element is `du dφ` (the classical spherical zone
area formula). Thus the normalized area measure projects to `du / 2` on
`[-1,1]`. The squared distance from the origin to the spherical sample point is
`s² + 2*s*t*u + t²` at radius `t`. Consequently its probability of lying in
the closed unit ball is the following spherical mean, with probability rather
than area normalization. The two conventions differ only by a positive constant.
-/

namespace OMA.S_mo_438284

open MeasureTheory Set

noncomputable def ballMean (t s : ℝ) : ℝ :=
  volume.real {u : ℝ | -1 ≤ u ∧ u ≤ 1 ∧ s^2 + 2*s*t*u + t^2 ≤ 1} / 2

theorem main : ∀ t : ℝ, 0 < t → t < 1 →
    ¬ DifferentiableAt ℝ (ballMean t) (1-t) := by
  sorry

end OMA.S_mo_438284
