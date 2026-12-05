import Mathlib

/-!
The question asks for a counterpart of Thales' semicircle theorem in higher dimensions. This file
states the version that holds in every dimension n: for points a, b, c of ℝⁿ, the angle at b is a
right angle exactly when b lies on the sphere with diameter [a, c].

Source: https://mathoverflow.net/questions/201370
-/

namespace OMA.S_mo_201370

/-- Thales' theorem in ℝⁿ: ∠ a b c = π/2 iff b is on the sphere with diameter a c. -/
theorem main : ∀ (n : ℕ) (a b c : EuclideanSpace ℝ (Fin n)),
    EuclideanGeometry.angle a b c = Real.pi / 2 ↔ b ∈ EuclideanGeometry.Sphere.ofDiameter a c := by
  sorry

end OMA.S_mo_201370
