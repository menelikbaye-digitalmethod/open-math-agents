import Mathlib

/-!
Does a positive almost-sure lower bound on the upper densities of the sets
assigned by a random map force a positive upper density of popular times?
Source: https://mathoverflow.net/questions/152981
-/

open Filter MeasureTheory

namespace OMA.S_mo_152981

noncomputable def countingRatio (S : Set ℕ) (n : ℕ) : ℝ := by
  classical
  exact ((Finset.range n).filter (fun t => t ∈ S)).card / (n : ℝ)

noncomputable def upperDensity (S : Set ℕ) : ℝ := limsup (countingRatio S) atTop

theorem main :
    ∀ (X : Type) [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
      (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℕ → Bool), Measurable f →
      ∀ a : ℝ, 0 < a → (∀ᵐ x ∂μ, a ≤ upperDensity {t | f x t = true}) →
        ∃ (b : ℝ) (S : Set ℕ), 0 < b ∧ b < upperDensity S ∧
          ∀ t ∈ S, ENNReal.ofReal b ≤ μ {x | f x t = true} := by sorry

end OMA.S_mo_152981
