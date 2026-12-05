import Mathlib

/-! # Well-posedness of a certain linear Cauchy-problem
Source: https://mathoverflow.net/questions/172232 -/
namespace OMA.S_mo_172232

/-- One spatial dimension, homogeneous equation and zero Cauchy data. -/
def Sol (a b u : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ ⊤ (fun p : ℝ × ℝ => u p.1 p.2) ∧
  (∀ t x, deriv (fun s => deriv (fun r => u r x) s) t +
    a t x * deriv (fun r => u r x) t + b t x * deriv (u t) x = 0) ∧
  (∀ x, u 0 x = 0 ∧ deriv (fun r => u r x) 0 = 0)

/-- Without regularity hypotheses on the coefficients, uniqueness fails
 even when the spatial transport coefficient vanishes identically. -/
theorem main : ∃ (a u v : ℝ → ℝ → ℝ), Sol a (fun _ _ => 0) u ∧
  Sol a (fun _ _ => 0) v ∧ ∃ t > 0, ∃ x, u t x ≠ v t x := by sorry
end OMA.S_mo_172232
