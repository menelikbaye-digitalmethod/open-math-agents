import Mathlib
/-! # Generalised Polya's urn with i.i.d. replacement
https://mathoverflow.net/questions/146421 -/
namespace OMA.S_mo_146421
open MeasureTheory Filter Topology
abbrev S := ℕ × ℕ
noncomputable def frac (s : S) : ℝ := (s.1 : ℝ) / ((s.1 + s.2 : ℕ) : ℝ)
noncomputable def step (μ : ℕ → ENNReal) (f : S → ENNReal) (s : S) : ENNReal :=
  ∑' k, μ k * (ENNReal.ofReal (frac s) * f (s.1+k,s.2) + ENNReal.ofReal (1-frac s) * f (s.1,s.2+k))
/-- Bounded continuous nonnegative tests characterize the limiting law. The one-step law is given in expectation form. -/
theorem main : ∀ (μ : ℕ → ENNReal), (∑' k, μ k = 1) → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (C : ℕ → Ω → S) (Z : Ω → ℝ), (∀ n, Measurable (C n)) → Measurable Z → (∀ᵐ ω ∂P, C 0 ω = (1,1)) → (∀ n (f : S → ENNReal), ∫⁻ ω, f (C (n+1) ω) ∂P = ∫⁻ ω, step μ f (C n ω) ∂P) → (∀ᵐ ω ∂P, Tendsto (fun n => frac (C n ω)) atTop (𝓝 (Z ω))) → ∀ (g : ℝ → ENNReal), Continuous g → (∀ x, g x ≤ 1) → Tendsto (fun n => ((step μ)^[n] (g ∘ frac)) (1,1)) atTop (𝓝 (∫⁻ ω, g (Z ω) ∂P)) := by sorry
end OMA.S_mo_146421
