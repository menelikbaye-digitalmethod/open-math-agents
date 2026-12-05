import Mathlib
/-! # Singularity of the solution of a PDE whose coefficients have zeros
https://mathoverflow.net/questions/288050

Endpoint generalized solutions to (1), tested against compactly supported C² functions. -/
namespace OMA.S_mo_288050
open MeasureTheory
noncomputable def adj (f : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  x*y*(1-y)*deriv (fun t => f (x,t)) y + (1/2)*x^2*y^2*(1-y)^2*deriv (deriv (fun t => f (x,t))) y + deriv (fun t => t*f (t,y) + (1/2)*deriv (fun s => f (s,y)) t) x
/-- Weak equation for dx times (a δ₀ + b δ₁). -/
theorem main : ∀ (a b : ℝ) (f : ℝ × ℝ → ℝ), ContDiff ℝ 2 f → HasCompactSupport f →
  a * (∫ x : ℝ, adj f x 0) + b * (∫ x : ℝ, adj f x 1) = 0 := by sorry
end OMA.S_mo_288050
