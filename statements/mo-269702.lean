import Mathlib
/-! # Geodesics of the complex affine group
https://mathoverflow.net/questions/269702
-/
namespace OMA.S_mo_269702
abbrev Path := ℝ → ℂ × ℂ
/-- Affinely parametrized geodesic equations of the left invariant metric
`(|dz|²+|da|²)/|a|²`, in its two complex coordinates. -/
def Geodesic (p : Path) : Prop :=
  let z := fun t => (p t).1
  let a := fun t => (p t).2
  ContDiff ℝ 2 z ∧ ContDiff ℝ 2 a ∧ ∀ t, a t ≠ 0 ∧
    deriv (deriv z) t = (2 * ((deriv a t / a t).re : ℂ)) * deriv z t ∧
    deriv (deriv a) t = (2 * ((deriv a t / a t).re : ℂ)) * deriv a t -
      ((‖deriv z t‖ ^ 2 + ‖deriv a t‖ ^ 2 : ℝ) : ℂ) / (starRingEnd ℂ (a t))
/-- A spiralling geodesic has no limiting Euclidean secant line at its
boundary endpoint: the squared unit direction in the normal complex plane
removes the sign ambiguity of an unoriented line. -/
theorem main : ∃ p : Path, Geodesic p ∧ (∀ t, (p t).1 = 0) ∧
    (¬ ∃ T : ℝ, 0 < T ∧ Function.Periodic p T) ∧
    Filter.Tendsto p Filter.atTop (nhds (0,0)) ∧
    ¬ ∃ u : ℂ, Filter.Tendsto (fun t => ((p t).2 / (‖(p t).2‖ : ℂ)) ^ 2)
      Filter.atTop (nhds u) := by sorry
end OMA.S_mo_269702
