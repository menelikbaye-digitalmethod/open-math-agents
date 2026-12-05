import Mathlib.Analysis.Normed.Module.Span
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory

namespace OMA.S_mo_419328

noncomputable def shift (k : ℤ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    Lp ℝ 2 (volume : Measure ℝ) :=
  Lp.compMeasurePreserving (fun x : ℝ => x - (k : ℝ))
    (measurePreserving_sub_right volume (k : ℝ)) f

def shiftSeriesSpace (φ : Lp ℝ 2 (volume : Measure ℝ)) :
    Set (Lp ℝ 2 (volume : Measure ℝ)) :=
  {f | ∃ c : ℤ → ℝ, Summable (fun k => (c k) ^ 2) ∧
    HasSum (fun k => c k • shift k φ) f}

noncomputable def shiftClosedSpan (φ : Lp ℝ 2 (volume : Measure ℝ)) :
    Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ)) :=
  (Submodule.span ℝ (Set.range (fun k : ℤ => shift k φ))).topologicalClosure

theorem main :
    ∃ φ : Lp ℝ 2 (volume : Measure ℝ),
      (∀ c : ℤ → ℝ, Summable (fun k => (c k) ^ 2) →
        Summable (fun k => c k • shift k φ)) ∧
      ¬ IsClosed (shiftSeriesSpace φ) ∧
      shiftSeriesSpace φ ≠ (shiftClosedSpan φ : Set (Lp ℝ 2 (volume : Measure ℝ))) := by
  sorry

end OMA.S_mo_419328
