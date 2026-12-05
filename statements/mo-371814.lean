import Mathlib

/-!
# MathOverflow 371814, the spherical octant bound

Source: https://mathoverflow.net/questions/371814

The first question asks for a simple improvement on pi / 2 as an upper
bound for the least area of a surface spanning the boundary of the first
octant of the unit sphere. A cone over its three quarter-circle arcs has
area at most 363 pi / 320 - 21 / 10, which gives such an improvement.

Vectors in three-dimensional Euclidean space are represented by three
coordinates. The three arcs are parametrized cyclically by the polar
angle from 0 to pi / 2. The apex lies strictly inside the unit ball, so
the segments from it to distinct boundary points meet only at the apex.
Each conical patch joins the apex to one of the arcs. Its area uses the
Euclidean length of the cross product of the displacement from the apex
and the arc tangent. The factor one half integrates the radial parameter.

MathOverflow status: a comment by user44143 gave an improvement by slicing off a spherical cap.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_371814

open scoped BigOperators

abbrev Vector := Fin 3 → ℝ

/-- The three arcs of the spherical octant boundary, in cyclic order. -/
noncomputable def arc (i : Fin 3) (t : ℝ) : Vector :=
  ![![Real.cos t, Real.sin t, 0], ![0, Real.cos t, Real.sin t], ![Real.sin t, 0, Real.cos t]] i

/-- Derivative of each arc with respect to the angle. -/
noncomputable def tangent (i : Fin 3) (t : ℝ) : Vector :=
  ![![-Real.sin t, Real.cos t, 0], ![0, -Real.sin t, Real.cos t], ![Real.cos t, 0, -Real.sin t]] i

/-- Squared Euclidean length of a three-coordinate vector. -/
noncomputable def lengthSq (v : Vector) : ℝ := ∑ j : Fin 3, v j ^ 2

/-- Area of the three conical patches spanning the octant boundary. -/
noncomputable def coneArea (p : Vector) : ℝ :=
  ∑ i : Fin 3, (1 / 2) * ∫ t in (0 : ℝ)..Real.pi / 2,
    Real.sqrt (lengthSq (crossProduct (arc i t - p) (tangent i t)))

theorem main : ∃ p : Vector, lengthSq p < 1 ∧
    coneArea p ≤ 363 * Real.pi / 320 - 21 / 10 ∧
    363 * Real.pi / 320 - 21 / 10 < Real.pi / 2 := by
  sorry

end OMA.S_mo_371814
