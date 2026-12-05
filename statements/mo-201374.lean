import Mathlib

/-!
The question asks about level sets defined in the style of Thales' theorem. This file states
Thales' theorem in the plane ℝ²: if [a, c] is a diameter of a circle s, then the angle at b is a
right angle exactly when b lies on s.

Source: https://mathoverflow.net/questions/201374
-/

namespace OMA.S_mo_201374

/-- Thales' theorem in ℝ²: for a diameter a c of s, ∠ a b c = π/2 iff b ∈ s. -/
theorem main : ∀ (s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) (a b c : EuclideanSpace ℝ (Fin 2)),
    s.IsDiameter a c → (EuclideanGeometry.angle a b c = Real.pi / 2 ↔ b ∈ s) := by
  sorry

end OMA.S_mo_201374
