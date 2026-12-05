import Mathlib

/-!
# The martingale test for a diffusion on the real line

Source: https://mathoverflow.net/questions/228950
Credit: @romechenko

The regular natural-scale diffusion is given by its Brownian time
change. The two divergent tail integrals are the natural-boundary
tests for its infinite endpoints. When both hold, the diffusion is
a true martingale for every starting point. The converse states the
two-sided martingale criterion in this model.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace OMA.S_mo_228950

noncomputable def clock {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (σ : ℝ → ℝ) (x : ℝ) (ω : Ω) (u : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ s in Set.Icc 0 (u : ℝ), ENNReal.ofReal ((σ (x + B s.toNNReal ω) ^ 2)⁻¹)

noncomputable def diffusion {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (σ : ℝ → ℝ) (x : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  x + B (sInf {u : ℝ≥0 | (t : ℝ≥0∞) ≤ clock B σ x ω u}) ω

abbrev history {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ s : Set.Iic t, MeasurableSpace.comap (X s.val) inferInstance

def IsMartingaleInHistory {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ t, Integrable (X t) P) ∧
  ∀ (s t : ℝ≥0), s ≤ t →
    ∀ A : Set Ω, @MeasurableSet Ω (history X s) A →
      (∫ ω in A, X t ω ∂P) = ∫ ω in A, X s ω ∂P

theorem main :
    ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℝ≥0 → Ω → ℝ) (σ : ℝ → ℝ),
      IsBrownianReal B P → (∀ t, Measurable (B t)) →
      (∀ ω, Continuous (fun t => B t ω)) →
      Measurable σ → (∀ x, σ x ≠ 0) →
      (∀ a b : ℝ, IntegrableOn (fun y => (σ y ^ 2)⁻¹) (Set.Icc a b)) →
      ((∀ x : ℝ, IsMartingaleInHistory P (diffusion B σ x)) ↔
        (∫⁻ y in Set.Iio (-1 : ℝ), ENNReal.ofReal (|y| / σ y ^ 2)) = ∞ ∧
        (∫⁻ y in Set.Ioi (1 : ℝ), ENNReal.ofReal (|y| / σ y ^ 2)) = ∞) := by
  sorry

end OMA.S_mo_228950
