import Mathlib
/-! # About the J-method of interpolation
https://mathoverflow.net/questions/469205

Use source and target sum spaces as E and F. For incomplete sum spaces,
express convergence to an element by computing the integral in the completion
and requiring that its value be the image of that element. -/
namespace OMA.S_mo_469205
open MeasureTheory UniformSpace
universe u v w

def HasIntegralIn {α : Type u} [MeasurableSpace α] {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure α) (f : α → E) (x : E) : Prop :=
  Integrable (fun a => (f a : Completion E)) μ ∧
    (∫ a, (f a : Completion E) ∂μ) = (x : Completion E)

theorem main : ∀ {α : Type u} [MeasurableSpace α] {E : Type v} {F : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure α) (T : E →L[ℝ] F) (f : α → E) (x : E),
    HasIntegralIn μ f x → HasIntegralIn μ (fun a => T (f a)) (T x) := by sorry
end OMA.S_mo_469205
