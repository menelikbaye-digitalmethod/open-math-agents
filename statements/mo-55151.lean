import Mathlib
/-! # Stable distributions for Lindeberg exchange strategy?
https://mathoverflow.stackexchange.com/questions/55151

Exchange for normalized sums with standard Cauchy reference law. A quadratic
one-input Fourier discrepancy suffices without a second moment. -/
namespace OMA.S_mo_55151
open MeasureTheory Filter Topology
open scoped MeasureTheory
noncomputable def sums (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n+1 => (sums μ n).conv μ
noncomputable def averages (μ : Measure ℝ) (n : ℕ) : Measure ℝ :=
  (sums μ n).map (fun x => (n : ℝ)⁻¹ * x)
theorem main : ∀ (S D : ProbabilityMeasure ℝ),
    (∀ t : ℝ, charFun (S : Measure ℝ) t = (Real.exp (-|t|) : ℂ)) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖charFun (D : Measure ℝ) t - charFun (S : Measure ℝ) t‖ ≤ C * t^2) →
    ∀ A : ℕ → ProbabilityMeasure ℝ, (∀ n, (A n : Measure ℝ) = averages D n) →
    Tendsto A atTop (𝓝 S) := by sorry
end OMA.S_mo_55151
