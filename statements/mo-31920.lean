import Mathlib

/-!
# Constant geodesic curvature of latitudes on the round sphere

Source: https://mathoverflow.net/questions/31920
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

For a latitude at height h and horizontal radius r on the unit
sphere, we check its spherical equation, periodicity, and constant
speed r. Its tangential acceleration is the ambient acceleration
plus r² times position. Dividing its squared length by the fourth
power of speed gives the constant squared geodesic curvature h²/r².
-/

namespace OMA.S_mo_31920

abbrev Vec := Fin 3 → ℝ

noncomputable def latitude (r h t : ℝ) : Vec := ![r*Real.cos t, r*Real.sin t, h]

noncomputable def sqNorm (v : Vec) : ℝ := (v 0)^2+(v 1)^2+(v 2)^2

noncomputable def tangentAcceleration (r h t : ℝ) : Vec :=
  fun i => deriv (fun s => deriv (fun u => latitude r h u i) s) t + r^2 * latitude r h t i

theorem main : ∀ (r h : ℝ) (hr : 0 < r) (hh : r^2+h^2 = 1) (t : ℝ),
    sqNorm (latitude r h t) = 1 ∧ latitude r h (t+2*Real.pi) = latitude r h t ∧
    sqNorm (fun i => deriv (fun s => latitude r h s i) t) = r^2 ∧
    sqNorm (tangentAcceleration r h t)/r^4 = h^2/r^2 := by
  sorry

end OMA.S_mo_31920
