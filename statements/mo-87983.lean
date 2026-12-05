import Mathlib.MeasureTheory.Measure.Regular

/-!
# Completeness of Borel measure

Source: https://mathoverflow.net/questions/87983

Let `X` be a compact Hausdorff space and `μ` a nonzero finite Borel measure without atoms
which is outer regular with respect to open sets and inner regular with respect to compact sets.
The question asks whether such a measure can be complete.

Formalization notes:
* The nonzero hypothesis `μ ≠ 0` excludes the degenerate zero measure on a finite space (such as
  a singleton), for which every subset is Borel and hence completeness holds trivially.
* Atomlessness is stated in its standard measure-theoretic form (`IsAtomless μ`): every
  measurable set of positive measure contains a measurable subset of strictly smaller positive
  measure.
-/

namespace OMA.S_mo_87983

open MeasureTheory

/-- A measure `μ` is atomless if every measurable set of positive measure contains a
measurable subset of strictly smaller positive measure. -/
def IsAtomless {X : Type*} [MeasurableSpace X] (μ : Measure X) : Prop :=
  ∀ s : Set X, MeasurableSet s → 0 < μ s →
    ∃ t : Set X, MeasurableSet t ∧ t ⊆ s ∧ 0 < μ t ∧ μ t < μ s

theorem main :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : MeasurableSpace X) (_ : BorelSpace X) (μ : Measure X),
      IsFiniteMeasure μ ∧ μ ≠ 0 ∧ IsAtomless μ ∧
      μ.OuterRegular ∧ μ.InnerRegular ∧ μ.IsComplete := by
  sorry

end OMA.S_mo_87983
