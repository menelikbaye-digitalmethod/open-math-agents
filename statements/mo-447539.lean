import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set

/-!
# Weighted exit costs under common martingale noise

Source: https://mathoverflow.net/questions/447539

For two initial positions sharing the same continuous martingale
increment, the survivor at the first exit has distance equal to
the initial separation from the corresponding boundary. The stopped
martingale moment identities give a quantitative bound on the difference
of expected accumulated costs.
-/

namespace OMA.S_mo_447539

def potential (x : ℝ) : ℝ := x*(1-x)

theorem main :
    (∀ x y m : ℝ, x ≤ y → x+m ∈ Icc (0:ℝ) 1 → y+m ∈ Icc (0:ℝ) 1 →
      ((x+m = 0 ∨ x+m = 1) ∨ (y+m = 0 ∨ y+m = 1)) →
      (x+m = 0 ∧ y+m = y-x) ∨ (y+m = 1 ∧ x+m = 1-(y-x))) ∧
    (∀ (p : ℝ → ℝ) (a b : ℝ), a ≤ b → (∀ s ∈ Icc a b, 1 ≤ p s) →
      IntervalIntegrable (fun t => 1+Real.log (p t)) volume a b →
      IntervalIntegrable p volume a b →
      0 ≤ (∫ t in a..b, 1+Real.log (p t)) ∧
        (∫ t in a..b, 1+Real.log (p t)) ≤ (∫ t in a..b, p t)) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (Cx Cy clock start step : Ω → ℝ) (δ : ℝ), δ ∈ Icc (0:ℝ) 1 →
      Integrable Cx μ → Integrable Cy μ → Integrable clock μ →
      Integrable (fun ω => potential (start ω)) μ →
      Integrable (fun ω => (2*start ω-1)*step ω) μ →
      Integrable (fun ω => (step ω)^2) μ →
      (∀ᵐ ω ∂μ, start ω = 0 ∨ start ω = δ ∨ start ω = 1-δ) →
      (∀ᵐ ω ∂μ, start ω+step ω ∈ Icc (0:ℝ) 1) →
      (∫ ω, (2*start ω-1)*step ω ∂μ) = 0 →
      (∫ ω, (step ω)^2 ∂μ) = (∫ ω, clock ω ∂μ) →
      (∀ᵐ ω ∂μ, |Cx ω-Cy ω| ≤ clock ω/2) →
      |(∫ ω, Cx ω ∂μ)-(∫ ω, Cy ω ∂μ)| ≤ δ*(1-δ)/2) := by
  sorry

end OMA.S_mo_447539
