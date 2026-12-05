import Mathlib
/-! # Spectral gaps and convergence of solutions
Source: https://mathoverflow.net/questions/389937

Spectral-theorem formulation: for the dissipative evolution exp(-t A), A ≥ 0,
let p be the stationary (kernel) component and μ the scalar spectral measure
of the initial datum minus p. A gap γ means μ is supported in [γ,∞).
The spectral theorem gives the mass and orbit identities below. The conclusion
is exponential convergence in norm to p. For the Fokker–Planck convention p
is the appropriately normalized equilibrium; for the backward generator the
kernel consists of constants, rather than exp(-V).
-/
namespace OMA.S_mo_389937
open MeasureTheory
 theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H]
      (u : ℝ → H) (p : H) (μ : Measure ℝ) [IsFiniteMeasure μ]
      (γ : ℝ), 0 < γ →
      (∀ᵐ x ∂μ, γ ≤ x) →
      μ.real Set.univ = ‖u 0 - p‖ ^ 2 →
      (∀ t : ℝ, 0 ≤ t → ‖u t - p‖ ^ 2 =
        ∫ x : ℝ, Real.exp (-2 * t * x) ∂μ) →
      ∀ t : ℝ, 0 ≤ t →
        ‖u t - p‖ ≤ Real.exp (-γ * t) * ‖u 0 - p‖ := by
  sorry
end OMA.S_mo_389937
