import Mathlib

/-! # How do spectrums interact with bi-Lipschitz maps?
https://mathoverflow.net/questions/243195

For distance-kernel integral operators, measure-preserving isometries onto the target transfer each continuous eigenspace by pullback, including its dimension.
-/
namespace OMA.S_mo_243195
open MeasureTheory

def mode {X : Type*} [MetricSpace X] [MeasurableSpace X] (μ : Measure X)
    (K : ℝ → ℝ) (a : ℝ) (f : C(X, ℝ)) : Prop :=
  ∀ x, (∫ y, K (dist x y) * f y ∂μ) = a * f x

theorem main : ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X]
    [CompactSpace Y] [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (e : X ≃ᵢ Y), MeasurePreserving e μ ν → ∀ K : ℝ → ℝ, Continuous K → ∀ a : ℝ,
    ∃ T : C(Y, ℝ) ≃ₗ[ℝ] C(X, ℝ), (∀ f x, T f x = f (e x)) ∧
      ∀ f, mode ν K a f ↔ mode μ K a (T f) := by sorry
end OMA.S_mo_243195
