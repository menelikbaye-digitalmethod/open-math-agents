import Mathlib
/-! # Using compactness method to prove the existence of a pathwise solution to an SPDE
https://mathoverflow.net/questions/216313

An abstract path-space criterion: verify pathwise relative sequential compactness,
identification of all strong subsequential limits as solutions on the original basis,
and pathwise uniqueness. -/
namespace OMA.S_mo_216313
open MeasureTheory Filter Topology
theorem main : ∀ {Ω E : Type*} [MeasurableSpace Ω],
    ∀ (μ : Measure Ω) [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
      [SecondCountableTopology E] [Nonempty E],
    (u : ℕ → Ω → E) → (Sol : Ω → E → Prop) → (∀ n, Measurable (u n)) →
    (∀ᵐ w ∂μ, ∀ s : ℕ → ℕ, StrictMono s → ∃ r : ℕ → ℕ, StrictMono r ∧
      ∃ x, Tendsto (fun n => u (s (r n)) w) atTop (𝓝 x)) →
    (∀ᵐ w ∂μ, ∀ (s : ℕ → ℕ) (x : E), StrictMono s →
      Tendsto (fun n => u (s n) w) atTop (𝓝 x) → Sol w x) →
    (∀ᵐ w ∂μ, ∀ x y, Sol w x → Sol w y → x = y) →
    ∃ U : Ω → E, AEMeasurable U μ ∧ ∀ᵐ w ∂μ, Sol w (U w) ∧
      Tendsto (fun n => u n w) atTop (𝓝 (U w)) := by sorry
end OMA.S_mo_216313
