import Mathlib
/-! # Where to use differential calculus on space of measures?
https://mathoverflow.net/questions/135615

Mean feedback transport translates a population by its own mean. Recover the input law from the output law, or calibrate a translation to a prescribed mean. We differentiate the mean constraint in random-variable lift coordinates, allowing arbitrary square-integrable perturbations of the law, not just translations.
-/
namespace OMA.S_mo_135615
open MeasureTheory
noncomputable def mean (μ : Measure ℝ) := ∫ x, x ∂μ
noncomputable def shift (a : ℝ) (μ : Measure ℝ) := μ.map (fun x => x + a)
noncomputable def feedback (μ : Measure ℝ) := shift (mean μ) μ
 def P2 (μ : Measure ℝ) := IsProbabilityMeasure μ ∧ MemLp (fun x : ℝ => x) 2 μ
theorem main : (∀ (μ : Measure ℝ), P2 μ → P2 (feedback μ) ∧ (∀ a : ℝ, mean (shift a μ) = 0 ↔ a = -mean μ) ∧ shift (-(mean (feedback μ))/2) (feedback μ) = μ ∧ feedback (shift (-(mean μ)/2) μ) = μ) ∧ (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X V : Ω → ℝ), Measurable X → Measurable V → MemLp X 2 P → MemLp V 2 P → HasDerivAt (fun t : ℝ => mean (P.map (fun ω => X ω + t * V ω))) (∫ ω, V ω ∂P) 0) := by sorry
end OMA.S_mo_135615
