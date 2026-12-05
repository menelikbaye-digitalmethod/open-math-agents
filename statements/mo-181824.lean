import Mathlib
/-!
# A linear axially symmetric function on a sphere
For u(x)=⟪a,x⟫, comparison with a rotation gives u(x)>u(Rx) exactly
on the intersection of the sphere with an open half-space whose normal is
`a - R⁻¹a`. Thus, unless the axis is fixed, that region is an open
hemisphere and both it and its opposite are nonempty. This is the linear
case of the example in the question.
Source: https://mathoverflow.net/questions/181824
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_181824

theorem main : ∀ (a b : EuclideanSpace ℝ (Fin 3)), a ≠ b →
  (∀ x, (inner ℝ a x > inner ℝ b x ↔ 0 < inner ℝ (a-b) x)) ∧
  (∃ x, ‖x‖ = 1 ∧ inner ℝ a x > inner ℝ b x) ∧
  (∃ x, ‖x‖ = 1 ∧ inner ℝ a x < inner ℝ b x) := by sorry
end OMA.S_mo_181824