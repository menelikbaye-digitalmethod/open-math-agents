import Mathlib

/-! # Idea behind intrinsic volumes
https://mathoverflow.net/questions/491814

A concrete planar polytope case of the exposed-face interpretation. In the planar
Kubota normalization the first intrinsic volume is half the integral (over angles
from 0 to π) of the length of the orthogonal projection. For any rectangle this
is half the sum of its exposed edge lengths (each edge has exterior angle 1/2).
-/
namespace OMA.S_mo_491814

noncomputable def projected (a b θ : ℝ) : Set ℝ :=
  (fun p : ℝ × ℝ => p.1 * Real.cos θ + p.2 * Real.sin θ) ''
    (Set.Icc 0 a ×ˢ Set.Icc 0 b)

noncomputable def width (a b θ : ℝ) := sSup (projected a b θ) - sInf (projected a b θ)

theorem main : ∀ a b : ℝ, 0 < a → 0 < b →
    (∫ θ in (0:ℝ)..Real.pi, width a b θ) / 2 = (a + b + a + b) / 2 := by sorry

end OMA.S_mo_491814
