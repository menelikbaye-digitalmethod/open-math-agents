import Mathlib
/-!
# Is the projection of an universally measurable set again universally measurable?
Source: https://mathoverflow.net/questions/453229
Credit: @Aryan-Poonacha
The source asks: But does there exist a universally measurable set (w.r.t. $(X \times Y,\mathcal{A}\otimes \mathcal{B}(Y))$) whose projection on $X$ is not universally measurable w.r.t. $X$?
It had no accepted answer on 2026-11-29. No other ask is omitted.
The answer and proof are this submission's own.
The existence question permits choosing the measurable base and the Polish factor. Universal measurability is membership in every finite-measure completion.
-/
namespace OMA.S_mo_453229
open MeasureTheory
theorem main :
    ∃ (X Y : Type) (mX : MeasurableSpace X) (tY : TopologicalSpace Y),
      letI : MeasurableSpace X := mX
      letI : TopologicalSpace Y := tY
      letI : MeasurableSpace Y := borel Y
      PolishSpace Y ∧ ∃ s : Set (X × Y),
        (∀ μ : Measure (X × Y), IsFiniteMeasure μ → NullMeasurableSet s μ) ∧
        ¬ (∀ ν : Measure X, IsFiniteMeasure ν → NullMeasurableSet (Prod.fst '' s) ν) := by
  sorry
end OMA.S_mo_453229
