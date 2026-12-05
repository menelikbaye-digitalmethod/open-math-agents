import Mathlib

/-!
# Existence of function minimising L¹ distance to a sequence of functions

Source: https://mathoverflow.net/questions/342507
-/

open MeasureTheory Filter
open scoped ENNReal

namespace OMA.S_mo_342507

noncomputable def intervalMeasure : Measure ℝ := volume.restrict (Set.Icc 0 1)

noncomputable abbrev IntervalL1 := Lp ℝ 1 intervalMeasure

noncomputable def asymptoticDistance (f : ℕ → IntervalL1) (g : IntervalL1) : ℝ :=
  limsup (fun n => dist g (f n)) atTop

/-- Distances of the L¹ classes are the integrals of the absolute
differences on the unit interval. -/
theorem main :
    ∀ f : ℕ → IntervalL1,
      (∀ n, ∃ u : ℝ → ℝ, ContinuousOn u (Set.Icc 0 1) ∧
        (f n : ℝ → ℝ) =ᵐ[intervalMeasure] u) →
      (∃ M : ℝ, 0 < M ∧ ∀ n, ∀ᵐ x ∂intervalMeasure, |f n x| < M) →
      ∃ g : IntervalL1, ∀ h : IntervalL1,
        asymptoticDistance f g ≤ asymptoticDistance f h := by
  sorry

end OMA.S_mo_342507
