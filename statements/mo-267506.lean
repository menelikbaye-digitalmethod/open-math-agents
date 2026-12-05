import Mathlib
/-! # Forward Ito integral
https://mathoverflow.net/questions/267506

Use the usual regularization ε ↓ 0. A sufficient condition independent of adaptedness is time constancy with an arbitrary random coefficient. On a standard Borel sample space one can choose this coefficient to encode the whole outcome. The result applies in particular to continuous realizations of Brownian motion. -/
namespace OMA.S_mo_267506
open MeasureTheory Filter Set
open scoped Topology
noncomputable def Q {Ω : Type*} (B : ℝ → Ω → ℝ) (C : Ω → ℝ) (t e : ℝ) (w : Ω) := ∫ s in (0:ℝ)..t, C w * ((B (min (s+e) t) w - B s w) / e)
def Good {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (B : ℝ → Ω → ℝ) (C : Ω → ℝ) := ∀ t : ℝ, 0 ≤ t → TendstoInMeasure μ (Q B C t) (𝓝[>] 0) (fun w => C w * (B t w - B 0 w))
theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℝ → Ω → ℝ), (∀ w, Continuous (fun s => B s w)) → Measurable (Function.uncurry B) → (∀ C : Ω → ℝ, Measurable C → Good μ B C) ∧ ∃ C : Ω → ℝ, Measurable C ∧ Good μ B C ∧ ∀ t : ℝ, 0 ≤ t → (⨆ s : Set.Icc 0 t, MeasurableSpace.comap (B s) inferInstance) ≤ (⨆ _s : Set.Icc 0 t, MeasurableSpace.comap C inferInstance) := by sorry
end OMA.S_mo_267506
