import Mathlib

/-!
# Fourier coefficient decay of a smooth periodic composition

Source: https://mathoverflow.net/questions/338042
Credit: @marcusbuffett

For the question about Cᵏ functions, the composition has Fourier coefficient
decay o(n⁻ᵏ). The period is 2π, as in the Fourier expansions in the question.
-/

namespace OMA.S_mo_338042

open Filter
open scoped Topology

noncomputable def coeff (f : ℝ → ℂ) (n : ℤ) : ℂ :=
  fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi) f n

theorem main :
    ∀ (k : ℕ) (f g : ℝ → ℝ),
      Function.Periodic f (2 * Real.pi) → Function.Periodic g (2 * Real.pi) →
      ContDiff ℝ k f → ContDiff ℝ k g →
      Tendsto (fun n : ℕ => (n : ℝ) ^ k * ‖coeff (fun x => (f (g x) : ℂ)) n‖)
        atTop (𝓝 0) := by sorry

end OMA.S_mo_338042
