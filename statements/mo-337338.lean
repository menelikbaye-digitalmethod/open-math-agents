import Mathlib
/-! # Sobolev tensor spaces and finite ranks — question 2
https://mathoverflow.net/questions/337338
-/
namespace OMA.S_mo_337338
open MeasureTheory Set
noncomputable def sq (f : ℝ → ℝ) : ℝ := ∫ x in Icc (-1 : ℝ) 1, (f x)^2
noncomputable def fullSq (f : ℝ → ℝ) : ℝ := sq f + sq (deriv f) + sq (deriv (deriv f))
/-- Even on smooth representatives on the interval, the second-order seminorm
cannot control the full Sobolev norm modulo constants. -/
theorem main : ¬ ∃ K : ℝ, 0 < K ∧ ∀ f : ℝ → ℝ, ContDiff ℝ ⊤ f →
    sInf (Set.range (fun c : ℝ => fullSq (fun x => f x - c))) ≤ K * sq (deriv (deriv f)) := by sorry
end OMA.S_mo_337338
