import Mathlib

/-!
# Quantitative CLT bound

Source: https://mathoverflow.net/questions/328622
Credit: @marcusbuffett
-/

namespace OMA.S_mo_328622

open scoped BigOperators

open MeasureTheory ProbabilityTheory Finset

noncomputable def normalizedLaw {n : ℕ} (μ : Fin n → Measure ℝ) : Measure ℝ :=
  (Measure.pi μ).map (fun x => (∑ i, x i) / Real.sqrt n)

def cost (p : ℝ × ℝ) : ℝ := |p.1 - p.2|

/-- Finite transport costs of couplings with the two prescribed marginals. -/
def costs (μ ν : Measure ℝ) : Set ℝ :=
  {r | ∃ γ : Measure (ℝ × ℝ), γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧
    Integrable cost γ ∧ (∫ p, cost p ∂γ) = r}

noncomputable def wassersteinOne (μ ν : Measure ℝ) : ℝ := sInf (costs μ ν)

/-- The transport bound for independent normalized sums and the obstruction
to the proposed uniform inverse-square-root improvement. The obstruction
already occurs for independent, centered, nondegenerate Gaussian variables
of one common variance different from one. -/
theorem main :
    (∀ (n : ℕ), 0 < n → ∀ (μ : Fin n → Measure ℝ)
      [∀ i, IsProbabilityMeasure (μ i)],
      (∀ i, (costs (μ i) (gaussianReal 0 1)).Nonempty) →
      wassersteinOne (normalizedLaw μ) (gaussianReal 0 1) ≤
        (∑ i, wassersteinOne (μ i) (gaussianReal 0 1)) / Real.sqrt n) ∧
    (∀ (D : Measure ℝ → Measure ℝ → ℝ),
      (∀ μ ν, μ ≠ ν → 0 < D μ ν) → ∀ C : ℝ,
      ∃ (n : ℕ) (_ : 0 < n) (μ : Fin n → Measure ℝ),
        (∀ i, IsProbabilityMeasure (μ i)) ∧ (∀ i, (∫ x, x ∂μ i) = 0) ∧
        D (normalizedLaw μ) (gaussianReal 0 1) >
          C * (⨆ i, D (μ i) (gaussianReal 0 1)) / Real.sqrt n) := by
  sorry

end OMA.S_mo_328622
