import Mathlib
/-! # Extremizing the integral part of an integro-differential equation
https://mathoverflow.net/questions/449113

The claimed Leibniz step for the endpoint-fixed perturbations, before imposing that a perturbation preserve the equation. The coordinates of `f` are the running value, endpoint value, running time and endpoint time. -/
namespace OMA.S_mo_449113
open MeasureTheory Set Filter Topology
noncomputable def integrand (f : (ℝ × ℝ × ℝ × ℝ) → ℝ) (x η : ℝ → ℝ) (t e s : ℝ) := f (x s + e * η s, x t + e * η t, s, t)
theorem main : ∀ (f : (ℝ × ℝ × ℝ × ℝ) → ℝ) (G : ℝ → ℝ → ℝ → ℝ) (x η : ℝ → ℝ) (t : ℝ), AnalyticOnNhd ℝ f univ → ContDiff ℝ 2 x → ContDiff ℝ 2 η → η t = 0 → Tendsto η atBot (𝓝 0) → (∀ u, G (x u) (deriv x u) (deriv (deriv x) u) = ∫ s in Iic u, f (x s,x u,s,u)) → (∀ e, IntegrableOn (integrand f x η t e) (Iic t)) → let D := fun s => deriv (fun e => integrand f x η t e s) 0; IntegrableOn D (Iic t) ∧ HasDerivAt (fun e => ∫ s in Iic t, integrand f x η t e s) (∫ s in Iic t, D s) 0 := by sorry
end OMA.S_mo_449113
