import Mathlib

/-!
# An ultrafilter-free formula for Haar measure on compact sets

Source: https://mathoverflow.net/questions/499430

At each compact set take the neighborhood limsup of the ratio of ordinary
translation covering numbers, with a fixed compact normalization set A₀.
Regularize by taking the infimum over compact neighborhoods of the input.
Dividing by the same quantity at A₀ gives its normalized Haar measure.
-/

namespace OMA.S_mo_499430

open Filter Set TopologicalSpace MeasureTheory
open scoped ENNReal

noncomputable def upper {G : Type*} [Group G] [TopologicalSpace G]
    (A₀ : PositiveCompacts G) (K : Compacts G) : ℝ≥0∞ :=
  Filter.limsup (fun U : OpenNhdsOf (1:G) =>
    ENNReal.ofReal (Measure.haar.prehaar (A₀ : Set G) (U : Set G) K)) atBot

noncomputable def regularized {G : Type*} [Group G] [TopologicalSpace G]
    (A₀ : PositiveCompacts G) (K : Compacts G) : ℝ≥0∞ :=
  ⨅ (B : Compacts G) (_ : (K : Set G) ⊆ interior (B : Set G)), upper A₀ B

theorem main : ∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] (A₀ : PositiveCompacts G),
    0 < regularized A₀ A₀.toCompacts ∧ regularized A₀ A₀.toCompacts < ⊤ ∧
    ∀ K : Compacts G, regularized A₀ K / regularized A₀ A₀.toCompacts =
      Measure.haarMeasure A₀ (K : Set G) := by
  sorry

end OMA.S_mo_499430
