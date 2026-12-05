import Mathlib

/-!
# Uniform-angle moments for the real projective line

Assuming a principal angle is uniform on [0,π/2], its mean is π/4 and its
variance is π²/48. These are the integral calculations for the G(2,1)
example; the Haar-to-uniform angle identification is not formalized here.

Source: https://mathoverflow.net/questions/320044
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_320044

open scoped Interval

theorem main :
  (2/Real.pi)*(∫ t in (0:ℝ)..(Real.pi/2), t) = Real.pi/4 ∧
  (2/Real.pi)*(∫ t in (0:ℝ)..(Real.pi/2), t^2) - (Real.pi/4)^2 = Real.pi^2/48 := by sorry

end OMA.S_mo_320044