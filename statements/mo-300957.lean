import Mathlib
/-! # Random contractions and contractions on the space of measures
https://mathoverflow.net/questions/300957
-/
namespace OMA.S_mo_300957
open MeasureTheory Set
open scoped NNReal
/-- The Prokhorov distance, using open ε-neighborhoods of Borel sets. -/
noncomputable def rho {S : Type*} [MetricSpace S] [MeasurableSpace S] (μ ν : ProbabilityMeasure S) : ℝ := sInf {e : ℝ | 0 < e ∧ ∀ A : Set S, MeasurableSet A → (μ : Measure S).real A ≤ (ν : Measure S).real {y | ∃ x ∈ A, dist x y < e} + e ∧ (ν : Measure S).real A ≤ (μ : Measure S).real {y | ∃ x ∈ A, dist x y < e} + e}
/-- Does a uniformly contractive random map give a contraction on laws? The law update uses an independent draw of the random map. -/
theorem main : ∀ (S Ω : Type) [MetricSpace S] [CompleteSpace S] [TopologicalSpace.SeparableSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (F : Ω → S → S), Measurable (Function.uncurry F) → (∃ k : ℝ≥0, k < 1 ∧ ∀ ω, LipschitzWith k (F ω)) → (∀ x : S, Integrable (fun ω => dist x (F ω x)) (P : Measure Ω)) → ∀ Φ : ProbabilityMeasure S → ProbabilityMeasure S, (∀ μ, (Φ μ : Measure S) = ((P : Measure Ω).prod (μ : Measure S)).map (Function.uncurry F)) → ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ μ ν, rho (Φ μ) (Φ ν) ≤ c * rho μ ν := by sorry
end OMA.S_mo_300957
