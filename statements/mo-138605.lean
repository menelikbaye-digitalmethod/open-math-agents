import Mathlib

/-! Source: https://mathoverflow.net/questions/138605 -/

open MeasureTheory
open scoped MeasureTheory ProbabilityTheory Topology

namespace OMA.S_mo_138605

/-- Does the conditional optional-sampling inequality hold on an event
on which the two stopping times are ordered? -/
theorem main : ∀ {Ω : Type} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ m)
    (Y : ℕ → Ω → ℝ), Supermartingale Y F μ →
    ∀ (t : ℕ) (S T : Ω → WithTop ℕ) (A : Set Ω),
    0 < t → IsStoppingTime F S → IsStoppingTime F T →
    (∀ ω, (t : WithTop ℕ) < S ω ∧ (t : WithTop ℕ) < T ω) →
    (∀ ω, S ω < ⊤ ∧ T ω < ⊤) →
    MeasurableSet A → (∀ ω ∈ A, S ω < T ω) →
    Integrable (stoppedValue Y S) μ → Integrable (stoppedValue Y T) μ →
    μ[A.indicator (stoppedValue Y T) | F t] ≤ᵐ[μ]
      μ[A.indicator (stoppedValue Y S) | F t] := by sorry

end OMA.S_mo_138605
