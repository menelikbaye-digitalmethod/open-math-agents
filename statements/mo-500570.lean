import Mathlib
/-! # Localized Yamada–Watanabe
https://mathoverflow.net/questions/500570

For the scalar SDE with b = 1, σ = 0 and x = 0 the stopped integral equation reduces to the identity in Sol. Constant lifetimes are stopping times for every filtration. -/
namespace OMA.S_mo_500570
open MeasureTheory ProbabilityTheory
noncomputable def stopped {Ω : Type*} (X : NNReal → Ω → ℝ) (τ : Ω → NNReal) (ω : Ω) (t : NNReal) := X (min t (τ ω)) ω
def Sol {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : NNReal → Ω → ℝ) (τ : Ω → NNReal) : Prop := ∀ᵐ ω ∂P, ∀ t, stopped X τ ω t = ((min t (τ ω) : NNReal) : ℝ)
theorem main : ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : NNReal → Ω → ℝ), IsBrownianReal W P →
    (∀ X Y τ υ, Sol P X τ → Sol P Y υ → ∀ᵐ ω ∂P, ∀ t : NNReal,
      X (min t (min (τ ω) (υ ω))) ω = Y (min t (min (τ ω) (υ ω))) ω) ∧
    ∃ X : NNReal → Ω → ℝ, Sol P X (fun _ => 1) ∧ Sol P X (fun _ => 2) ∧
      Measure.map (stopped X (fun _ => 1)) P ≠ Measure.map (stopped X (fun _ => 2)) P := by sorry
end OMA.S_mo_500570
