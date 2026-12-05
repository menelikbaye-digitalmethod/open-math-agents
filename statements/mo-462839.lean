import Mathlib

/-!
# The Hausdorff measure of intersection of annulus and conformal curve

Source: https://mathoverflow.net/questions/462839
Credit: @Aryan-Poonacha

A planar conformal map is holomorphic with nonvanishing derivative. The balls are open.
-/
namespace OMA.S_mo_462839
open Set MeasureTheory

theorem main : ∀ (Ω : Set ℂ) (g : ℂ → ℂ), IsOpen Ω → SimplyConnectedSpace Ω →
    (∀ t ∈ Icc (0:ℝ) 1, (t:ℂ) ∈ Ω) → DifferentiableOn ℂ g Ω →
    (∀ w ∈ Ω, deriv g w ≠ 0) →
    let Γ := (fun t : ℝ => g (t:ℂ)) '' Icc 0 1
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ z ∈ Γ, ∀ r ρ : ℝ, 0 < r → 0 < ρ →
      Measure.hausdorffMeasure 1 (Γ ∩ (Metric.ball z (r+ρ) \ Metric.ball z (r-ρ))) ≤
        ENNReal.ofReal (C * ρ^δ) := by
  sorry

end OMA.S_mo_462839
