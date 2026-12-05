import Mathlib

/-!
# MathOverflow 400841

Source: https://mathoverflow.net/questions/400841

Is every analytic set `A` in the unit interval `[0,1]` the projection of a Borel set
`B` in `[0,1] × [0,1]` such that for every regular Borel probability measure `μ` on
`[0,1]` with `μ(A) = 1`, there is some `y ∈ [0,1]` for which the slice integral
`∫ 1_B(x,y) μ(dx)` is strictly positive?
-/

open MeasureTheory Set

namespace OMA.S_mo_400841

/-- The closed unit interval, as in the source. -/
abbrev I : Type := Icc (0 : ℝ) 1

theorem main :
    ∀ (A : Set I), AnalyticSet A →
      ∃ B : Set (I × I),
        MeasurableSet B ∧
          Prod.fst '' B = A ∧
            ∀ (μ : Measure I) [IsProbabilityMeasure μ] [μ.Regular],
              μ A = 1 →
                ∃ y : I, 0 < ∫ x, B.indicator (fun _ => (1 : ℝ)) (x, y) ∂μ := by
  sorry

end OMA.S_mo_400841
