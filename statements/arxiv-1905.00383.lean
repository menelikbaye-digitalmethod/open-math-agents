import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-!
# Conditional expectation on the trace of an event

Ewain Gwynne and Jason Miller, *Existence and uniqueness of the Liouville
quantum gravity metric for γ ∈ (0,2)*, equation (4.24) in the proof of Lemma 4.9.
https://arxiv.org/abs/1905.00383

If the trace of the first σ-algebra on E is measurable for the enlarged
second σ-algebra, iterated conditioning of the indicator of H ∩ E
agrees with conditioning on the first σ-algebra, on their shared event A.
-/
namespace OMA.S_arxiv_1905_00383

open MeasureTheory Set

theorem main : ∀ {Ω : Type*} [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F G : MeasurableSpace Ω) (E A H : Set Ω),
    F ≤ m₀ → G ≤ m₀ → MeasurableSet[m₀] E → MeasurableSet[m₀] H →
    MeasurableSet[F] A → MeasurableSet[G] A →
    (∀ S : Set Ω, MeasurableSet[F] S →
      MeasurableSet[G ⊔ MeasurableSpace.generateFrom {E}] (S ∩ E)) →
    let f := (H ∩ E).indicator (fun _ => (1 : ℝ))
    A.indicator (μ[μ[f | G ⊔ MeasurableSpace.generateFrom {E}] | F]) =ᵐ[μ]
      A.indicator (μ[f | F]) := by
  sorry

end OMA.S_arxiv_1905_00383
