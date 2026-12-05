import Mathlib

/-!
# Inverting conditional expectation in the process's own filtration

Conditional expectations are identified up to almost-sure equality at each time. With raw natural filtrations, the given process must also be measurable with respect to the candidate process's history at each time.

Source: https://mathoverflow.net/questions/255706
Credit: @marcusbuffett
-/

namespace OMA.S_mo_255706

open MeasureTheory

theorem main : ∀ {Ω ι E : Type*} [m : MeasurableSpace Ω] [Preorder ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : ι → Ω → E) (hx : ∀ t, StronglyMeasurable (X t))
    (hy : ∀ t, StronglyMeasurable (Y t)), (∀ t, Integrable (X t) μ) →
    let F := Filtration.natural X hx
    let G := Filtration.natural Y hy
    (G ≤ F ∧ ∀ t, μ[X t | F t] =ᵐ[μ] Y t) ↔
      Adapted F Y ∧ ∀ t, X t =ᵐ[μ] Y t := by sorry

end OMA.S_mo_255706
