import Mathlib

/-!
Source: https://mathoverflow.net/questions/414813

Can the higher-order information matrix in the Bhattacharyya bound be
recovered from a statistical divergence? Use Pearson's chi-squared divergence
to the law at the parameter of evaluation. With that law as reference measure,
a nearby law has likelihood ratio r and its divergence is the squared L²
distance of r from one.

Polarizing this divergence using two model laws and their equal mixture
gives a kernel with two independently variable parameters. Its mixed
derivative of orders i and j is the corresponding Bhattacharyya matrix entry,
the expected product of the i-th and j-th derivatives of the likelihood
ratio. The local L² differentiability hypothesis makes these scores and
derivatives meaningful for discrete or continuous observations.

There was no posted answer on MathOverflow.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_414813

open MeasureTheory

noncomputable def pearson {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (r : Lp ℝ 2 μ) : ℝ :=
  ‖r - Lp.const 2 μ (1 : ℝ)‖ ^ 2

noncomputable def polarized {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (r s : Lp ℝ 2 μ) : ℝ :=
  2 * pearson μ ((1 / 2 : ℝ) • (r + s)) - (pearson μ r + pearson μ s) / 2

theorem main : ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r : ℝ → Lp ℝ 2 μ) (θ : ℝ) (K : ℕ),
    r θ = Lp.const 2 μ (1 : ℝ) →
    (∀ᶠ t in nhds θ, (∀ᵐ x ∂μ, 0 ≤ r t x) ∧ (∫ x, r t x ∂μ) = 1) →
    ContDiffAt ℝ K r θ → ∀ i j : ℕ, 0 < i → i ≤ K → 0 < j → j ≤ K →
    (∫ x, (iteratedDeriv i r θ) x * (iteratedDeriv j r θ) x ∂μ) =
      iteratedDeriv i (fun a => iteratedDeriv j (fun b => polarized μ (r a) (r b)) θ) θ := by
  sorry

end OMA.S_mo_414813
