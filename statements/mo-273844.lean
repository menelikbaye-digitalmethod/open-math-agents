import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OMA.S_mo_273844

noncomputable def approximationError {Ω : Type} [m₀ : MeasurableSpace Ω] (μ : @Measure Ω m₀)
    (m : MeasurableSpace Ω) (X : Ω → ℝ) : ℝ :=
  sInf { d | ∃ g : Ω → ℝ, StronglyMeasurable[m] g ∧ Integrable g μ ∧
    d = ∫ x, ‖X x - g x‖ ∂μ }

noncomputable def uniform : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (volume.restrict (Icc (-1) 1))

noncomputable def signPayoff (x : ℝ) : ℝ :=
  if x < 0 then -1 else if 0 < x then 1 else 0

noncomputable def stopped (q : ℝ) (Y : ℝ → ℝ) (x : ℝ) : ℝ :=
  if |x| ≤ q then 0 else Y x

noncomputable def observation (q : ℝ) : ℝ → ℝ := stopped q id

noncomputable abbrev information (q : ℝ) : MeasurableSpace ℝ :=
  (inferInstance : MeasurableSpace ℝ).comap (observation q)

theorem main :
    (∀ {Ω : Type} [m₀ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (m : MeasurableSpace Ω) (X : Ω → ℝ) (ε : ℝ),
      m ≤ m₀ → Integrable X μ → 0 < ε →
      μ.real {x | ε < ‖(μ[X | m]) x - X x‖} ≤ 2 * @approximationError Ω m₀ μ m X / ε) ∧
    IsProbabilityMeasure uniform ∧
    (∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      (uniform[signPayoff | information q]) =ᵐ[uniform] stopped q signPayoff ∧
      (uniform[(id : ℝ → ℝ) | information q]) =ᵐ[uniform] observation q ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 →
        uniform.real {x | ε < ‖(uniform[signPayoff | information q]) x - signPayoff x‖} = q) ∧
      (∀ ε : ℝ, 0 < ε →
        uniform.real {x | ε < ‖(uniform[(id : ℝ → ℝ) | information q]) x - x‖} = max (q - ε) 0)) ∧
    (∀ q : ℕ → ℝ, Antitone q → (∀ n, 0 ≤ q n) → Tendsto q atTop (𝓝 0) →
      Monotone (fun n ↦ information (q n)) ∧ (⨆ n, information (q n)) = (inferInstance : MeasurableSpace ℝ)) := by
  sorry

end OMA.S_mo_273844

