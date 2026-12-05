import Mathlib
/-! # Approximation of Hölder functions by Fourier series
https://mathoverflow.net/questions/441596

General compact full-support version: take X to be the domain closure, μ its volume, and b the complete orthonormal Neumann basis represented by ψ. Absolute summability weighted by uniform norms suffices; no Hölder estimate is needed. -/
namespace OMA.S_mo_441596
open MeasureTheory Filter
open scoped Topology
theorem main : ∀ {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] (f : C(X, ℝ)) (ψ : ℕ → C(X, ℝ)) (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)), (∀ k, b k = ContinuousMap.toLp 2 μ ℝ (ψ k)) → ∀ (c : ℕ → ℝ), (∀ k, c k = ∫ x, f x * ψ k x ∂μ) → Summable (fun k => |c k| * ‖ψ k‖) → Tendsto (fun n => ‖f - ∑ k ∈ Finset.range (n+1), c k • ψ k‖) atTop (𝓝 0) := by sorry
end OMA.S_mo_441596
