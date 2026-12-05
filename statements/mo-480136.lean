import Mathlib
/-! # Approximate solutions to a perturbed oscillator
https://mathoverflow.net/questions/480136 -/
namespace OMA.S_mo_480136
open Filter Topology
 theorem main : ∀ (ω : ℝ), 0 < ω → ∀ f x : ℝ → ℝ, Tendsto f atBot (𝓝 0) → Tendsto f atTop (𝓝 0) → ContDiff ℝ 2 x → (∀ t, deriv (deriv x) t = -ω^2 * x t + f t * x t) → ∃ A φ B ψ : ℝ, Tendsto (fun t => x t - A * Real.sin (ω*t+φ)) atBot (𝓝 0) ∧ Tendsto (fun t => x t - B * Real.sin (ω*t+ψ)) atTop (𝓝 0) := by sorry
end OMA.S_mo_480136
