import Mathlib

namespace OMA.S_mo_158441

open MeasureTheory
open scoped CompactlySupported

def QuotientInvariant (G Q : Type*) [AddGroup G] [TopologicalSpace Q]
    [MeasurableSpace Q] [VAdd G Q] (σ : Measure Q) : Prop :=
  σ.Regular ∧ Measure.IsOpenPosMeasure σ ∧ VAddInvariantMeasure G Q σ

theorem main : ∀ (G : Type) [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular] (H : AddSubgroup G), IsClosed (H : Set G) →
    letI := borel (G ⧸ H)
    (∃ σ : Measure (G ⧸ H), QuotientInvariant G (G ⧸ H) σ) →
    ∃ σ : Measure (G ⧸ H), QuotientInvariant G (G ⧸ H) σ ∧
      ∃ χ : C_c(G, ℝ), (∀ g, 0 ≤ χ g) ∧ (∫ g, χ g ∂μ) = 1 ∧
        ∀ f : C_c(G ⧸ H, ℝ), (∫ x, f x ∂σ) = ∫ g, χ g * f (g : G ⧸ H) ∂μ := by
  sorry

end OMA.S_mo_158441
