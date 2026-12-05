import Mathlib
/-! # Integral of second fundamental form
https://mathoverflow.net/questions/272508

Write `μ` for the volume measure of the boundary, `T x` for its tangent space,
`g x` for the gradient, and `B x` for the second fundamental form. The estimate
works for any field of bilinear maps and any vector field. `V` is a fixed target
(e.g. ℝ for a signed scalar second fundamental form); normal vectors in varying
fibers must first be identified with vectors in a common space to integrate them.
-/
namespace OMA.S_mo_272508
open MeasureTheory

theorem main : ∀ {N V : Type*} [MeasurableSpace N] (μ : Measure N)
    (T : N → Type*) [∀ x, NormedAddCommGroup (T x)] [∀ x, NormedSpace ℝ (T x)]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (B : ∀ x, T x →L[ℝ] T x →L[ℝ] V) (g : ∀ x, T x),
    Integrable (fun x => B x (g x) (g x)) μ →
    Integrable (fun x => ‖B x‖ * ‖g x‖ ^ 2) μ →
    (‖∫ x, B x (g x) (g x) ∂μ‖ ≤ ∫ x, ‖B x‖ * ‖g x‖ ^ 2 ∂μ) ∧
    ∀ C : ℝ, (∀ x, ‖B x‖ ≤ C) → Integrable (fun x => ‖g x‖ ^ 2) μ →
      ‖∫ x, B x (g x) (g x) ∂μ‖ ≤ C * ∫ x, ‖g x‖ ^ 2 ∂μ := by sorry
end OMA.S_mo_272508
