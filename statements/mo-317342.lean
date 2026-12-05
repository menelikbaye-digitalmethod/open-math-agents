import Mathlib
/-! # Explicit parametrization of closed space curves of constant curvature
https://mathoverflow.net/questions/317342 -/
namespace OMA.S_mo_317342
open Real
open scoped ContDiff
noncomputable def T (t : ℝ) : Fin 3 → ℝ := ![cos t, sin t * cos (2*t), sin t * sin (2*t)]
noncomputable def w (t : ℝ) := √(1 + 4 * sin t ^ 2)
noncomputable def curve (t : ℝ) (i : Fin 3) := ∫ s in (0:ℝ)..t, w s * T s i
/-- In Cartesian coordinates, the curvature is the speed of the unit tangent divided by the speed of the curve. -/
theorem main : (∀ i, ContDiff ℝ ∞ (fun t => curve t i)) ∧ Function.Periodic curve (2*π) ∧
 (∀ t, 0 < w t ∧ (∀ i, deriv (fun s => curve s i) t = w t * T t i) ∧ (∑ i, T t i ^ 2) = 1 ∧ (∑ i, (deriv (fun s => T s i) t)^2) = w t ^ 2) ∧
 (∀ a b c d : ℝ, (∀ t, a * curve t 0 + b * curve t 1 + c * curve t 2 = d) → a = 0 ∧ b = 0 ∧ c = 0) := by sorry
end OMA.S_mo_317342
