import Mathlib
/-! # Kernel of the adjoint of the infinitesimal generator of Levy SDE
https://mathoverflow.net/questions/371365

On the circle of circumference one take a standard Brownian motion plus an independent
rate-one compound Poisson process with uniform jumps. In Fourier coordinates the forward
equation has diffusion symbol -2π²k² and jump symbol -1 off the constant mode.
We use the Wiener algebra of densities (absolutely summable Fourier coefficients).
-/
namespace OMA.S_mo_371365
open Filter Topology
noncomputable def rate (k : ℤ) : ℝ := if k = 0 then 0 else 2 * Real.pi ^ 2 * (k : ℝ)^2 + 1
noncomputable def flow (c : ℤ → ℂ) (t : ℝ) (k : ℤ) : ℂ := Real.exp (-rate k * t) * c k
def uniform (k : ℤ) : ℂ := if k = 0 then 1 else 0
theorem main : ∀ c : ℤ → ℂ, c 0 = 1 → Summable (fun k => ‖c k‖) →
  ((∀ k, (rate k : ℂ) * c k = 0) ↔ c = uniform) ∧
  Tendsto (fun t : ℝ => ∑' k, ‖flow c t k - uniform k‖) atTop (𝓝 0) := by sorry
end OMA.S_mo_371365
