import Mathlib

/-!
# Integral estimate for the solution of the heat equation

Source: https://mathoverflow.net/questions/355560
Credit: @dzako

The spatial operator is the Euclidean Laplacian. A finite-dimensional real
inner product space represents Euclidean space in arbitrary dimension. The
spatial measure is Lebesgue measure up to a positive normalization, which
does not affect the sign. Both levels of the displayed integral are required
to exist. The question is stated for smooth classical data.
-/

namespace OMA.S_mo_355560

open MeasureTheory Set
open scoped ContDiff Laplacian

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (μ : Measure E) [μ.IsAddHaarMeasure]
      (T : ℝ) (u f : ℝ → E → ℝ) (φ : ℝ → ℝ),
      0 < T → ContDiff ℝ ∞ (Function.uncurry u) → ContDiff ℝ ∞ (Function.uncurry f) →
      ContDiff ℝ ∞ φ → Monotone φ → (∀ x, u 0 x = 0) →
      (∀ t ∈ Icc 0 T, ∀ x, HasDerivAt (fun s => u s x) (f t x + (Δ (u t)) x) t) →
      (∀ t ∈ Icc 0 T, Integrable (fun x => φ (f t x) * (-(Δ (u t)) x)) μ) →
      IntervalIntegrable (fun t => ∫ x, φ (f t x) * (-(Δ (u t)) x) ∂μ) volume 0 T →
      0 ≤ ∫ t in 0..T, ∫ x, φ (f t x) * (-(Δ (u t)) x) ∂μ := by
  sorry

end OMA.S_mo_355560
