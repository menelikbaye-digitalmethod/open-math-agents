import Mathlib

open scoped ENNReal Topology
open MeasureTheory

namespace OMA.S_mo_103733

/-- A compact subgroup admits arbitrarily small simultaneously invariant open
neighborhoods. A conjugation that decreases Haar measure by a factor (d) below
one obstructs relative overlap above (1-arepsilon) when (d<1-arepsilon). -/
theorem main :
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      (K : Subgroup G), IsCompact (K : Set G) →
      ∀ U : Set G, U ∈ 𝓝 (1 : G) →
        ∃ V : Set G, IsOpen V ∧ 1 ∈ V ∧ V ⊆ U ∧
          ∀ g ∈ K, (fun x => g * x * g⁻¹) '' V = V) ∧
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [Measure.IsHaarMeasure μ] [Measure.InnerRegular μ]
      (g : G) (ε : ℝ≥0∞) (V : Set G),
      MeasurableSet V → μ V ≠ 0 → μ V ≠ ∞ →
      (Measure.modularCharacterFun g : ℝ≥0∞) < 1 - ε →
      ¬ (1 - ε) * μ V < μ (V ∩ ((fun x => g * x * g⁻¹) '' V))) := by
  sorry

end OMA.S_mo_103733
