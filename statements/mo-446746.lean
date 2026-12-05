import Mathlib

/-!
# Fitting with an increasing rough loss

Source: https://mathoverflow.net/questions/446746
Credit: @pq321

The question asks for optimization and statistical conclusions. A discontinuous
increasing loss can prevent attainment even on a compact interval. A uniform
bound on discrepancies of error threshold probabilities still controls the
population risk of approximate empirical minimizers. The loss in the latter
statement is shifted to have range in [0,M] on the observed errors.
-/

open Set MeasureTheory
namespace OMA.S_mo_446746

noncomputable def jumpLoss (z : ℝ) : ℝ := z + if 3 ≤ z then 1 else 0

noncomputable def fit (t : ℝ) : ℝ := (jumpLoss (3-t) + jumpLoss (1+2*t)) / 2

noncomputable def risk {Ω Θ : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (e : Θ → Ω → ℝ) (ℓ : ℝ → ℝ) (θ : Θ) : ℝ := ∫ z, ℓ (e θ z) ∂P

theorem main :
    (StrictMono jumpLoss ∧ ∀ t ∈ Icc (0:ℝ) 1, ∃ s ∈ Icc (0:ℝ) 1, fit s < fit t) ∧
    (∀ {Ω Θ : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
      [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
      (e : Θ → Ω → ℝ) (ℓ : ℝ → ℝ) (M δ η : ℝ)
      (_he : ∀ θ, Measurable (e θ)) (_hℓ : Monotone ℓ)
      (_hM : 0 ≤ M) (_hb : ∀ θ z, ℓ (e θ z) ∈ Icc 0 M)
      (_hδ : ∀ θ (U : Set ℝ), IsUpperSet U →
        |P.real (e θ ⁻¹' U) - Q.real (e θ ⁻¹' U)| ≤ δ),
      (∀ θ, |risk P e ℓ θ - risk Q e ℓ θ| ≤ M*δ) ∧
      ∀ u v, risk Q e ℓ u ≤ risk Q e ℓ v + η →
        risk P e ℓ u ≤ risk P e ℓ v + 2*M*δ + η) := by
  sorry

end OMA.S_mo_446746
