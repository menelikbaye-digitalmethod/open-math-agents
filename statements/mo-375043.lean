import Mathlib
/-! # Extension of differentiable structure to guarantee continuous extension of prescribed vector fields
https://mathoverflow.net/questions/375043

Local chart obstruction for the fields `|y|⁻¹ ∂x` and `|y|⁻² ∂x`. In fact even the first cannot extend. Chart components of a continuous extension, pulled back to the source of a chart, must be continuous there.
-/
namespace OMA.S_mo_375043
abbrev P := ℝ × ℝ

theorem main : ∀ (c : OpenPartialHomeomorph P P), (0 : P) ∈ c.source →
 (∀ p ∈ c.source, p.2 < 0 → DifferentiableAt ℝ c p) →
 ¬ ∃ V : P → P, ContinuousOn V c.source ∧ ∀ p ∈ c.source, p.2 < 0 →
 V p = fderiv ℝ c p (|p.2|⁻¹ • ((1,0) : P)) := by sorry
end OMA.S_mo_375043
