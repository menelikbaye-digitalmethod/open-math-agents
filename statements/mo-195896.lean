import Mathlib

/-!
# Almost sure propagation of convergence of stationary conditional forecasts

Source: https://mathoverflow.net/questions/195896
Credit: @strickvl

Forecasts are conditional expectations of partial sums, so their pointwise
limits express ordinary ordered series convergence, including conditional
convergence. Finite linearity of conditional expectation identifies the
forecast with the sum of the individual forecasts outside a null set.

The initial sigma field G increases under forward observations, expressed by
G-measurability of the inverse shift. The second assertion answers the
original question. Integrability suffices throughout.
-/
namespace OMA.S_mo_195896

open MeasureTheory Filter
open scoped Topology

noncomputable def forecast {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (G : MeasurableSpace Ω) (T : Ω → Ω) (f : Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  μ[fun x => ∑ j ∈ Finset.range (n+1), f (T^[j] x) | G]

def converges (s : ℕ → ℝ) : Prop := ∃ a : ℝ, Tendsto s atTop (𝓝 a)

theorem main :
    ∀ (Ω : Type*) (G m : MeasurableSpace Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
      (T : Ω ≃ᵐ Ω) (f : Ω → ℝ),
      G ≤ m → Measurable[G,G] T.symm → Ergodic T μ → Measurable[G] f → Integrable f μ →
      let V := forecast μ G T f
      ((∃ B : Set Ω, MeasurableSet[G] B ∧ 0 < μ B ∧
          ∀ x ∈ B, converges (fun n => V n x)) →
        ∀ᵐ x ∂μ, converges (fun n => V n x)) ∧
      ((∀ᵐ x ∂μ, converges (fun n => f x * V n x)) →
        ∀ᵐ x ∂μ, converges (fun n => V n x)) := by
  sorry

end OMA.S_mo_195896
