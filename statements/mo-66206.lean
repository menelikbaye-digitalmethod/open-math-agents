import Mathlib

/-!
# Fourier transforms of characteristic functions

Source: https://mathoverflow.net/questions/66206
Credit: @Aryan-Poonacha

‘Is there a measurable subset E ⊂ S¹, such that ∑ |χ̂_E(n)|² · α(|n|) = ∞?’
The answer is yes for every increasing unbounded weight as in the question.
The moments use normalized Haar measure. Divergence of this nonnegative series
is expressed as failure of summability. The Cantor-set and generic-set questions
are left out. There were two posted answers but no accepted answer on 2026-11-29 UTC.
The comments were read on 2026-11-29. The answer follows fedja's comment of
2011-05-27. The formal proof given here is this submission's own.
-/

namespace OMA.S_mo_66206

open MeasureTheory

theorem main : ∀ (α : ℕ → ℝ), (∀ n, 1 ≤ α n) → Monotone α →
    Filter.Tendsto α Filter.atTop Filter.atTop →
    ∃ E : Set UnitAddCircle, MeasurableSet E ∧
      ¬ Summable (fun n : ℤ =>
        ‖∫ t in E, (fourier n : C(UnitAddCircle, ℂ)) t‖ ^ 2 * α n.natAbs) := by
  sorry

end OMA.S_mo_66206
