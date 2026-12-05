import Mathlib

/-!
# Existence of disintegrations for improper priors on locally-compact groups

Source: https://mathoverflow.net/questions/441351
Credit: @marcusbuffett

The proposed disintegration need not exist, even for the additive real
group acting on itself by translations and with Lebesgue Haar measure.
The counterexample allows arbitrary measure-valued kernels.
-/

open MeasureTheory Set

namespace OMA.S_mo_441351

def observation (γ : ℝ → ℝ) (θ g : ℝ) : ℝ := -γ (-g + θ) + g

theorem main :
    ∃ (γ : ℝ → ℝ) (θ : ℝ), Measurable γ ∧
      ¬ ∃ K : ℝ → Measure ℝ,
        ∀ B : Set ℝ, MeasurableSet B →
          Measurable (fun t ↦ K t B) ∧
            volume B = ∫⁻ t, K t B ∂(Measure.map (observation γ θ) volume) := by
  sorry

end OMA.S_mo_441351
