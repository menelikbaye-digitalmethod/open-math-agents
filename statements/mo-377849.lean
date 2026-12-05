import Mathlib
/-! # Convexity of the scalar product in the Alexandrov space
https://mathoverflow.net/questions/377849

We use the intrinsic metric data of the tangent cone: its vertex, radial dilations and cone cosine law, and the squared-distance form of Euclidean lower triangle comparison (tangent cones are CBB(0)). A point at fraction t of a minimizing segment is specified by its two distances to the endpoints. -/
namespace OMA.S_mo_377849

theorem main : ∀ (T : Type*) [MetricSpace T] (o : T) (dilate : ℝ → T → T) (angle : T → T → ℝ),
  (∀ x u r, 0 ≤ r → dist x (dilate r u) ^ 2 = dist o x ^ 2 + (r * dist o u) ^ 2 - 2 * r * (dist o x * dist o u * Real.cos (angle x u))) →
  (∀ (x y z q : T) (t : ℝ), 0 ≤ t → t ≤ 1 → dist x z = t * dist x y → dist z y = (1-t) * dist x y →
    (1-t) * dist x q ^ 2 + t * dist y q ^ 2 - t*(1-t)*dist x y ^ 2 ≤ dist z q ^ 2) →
  ∀ (u x y z : T) (t : ℝ), 0 ≤ t → t ≤ 1 → dist x z = t * dist x y → dist z y = (1-t) * dist x y →
  dist o z * dist o u * Real.cos (angle z u) ≤ (1-t)*(dist o x * dist o u * Real.cos (angle x u)) + t*(dist o y * dist o u * Real.cos (angle y u)) := by sorry
end OMA.S_mo_377849
