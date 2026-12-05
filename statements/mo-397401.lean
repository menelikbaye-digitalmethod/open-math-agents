import Mathlib

namespace OMA.S_mo_397401

open MeasureTheory ProbabilityTheory

noncomputable local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩

noncomputable def given {S : Type} (ζ : S → Circle) := MeasurableSpace.comap ζ (borel Circle)

theorem main : ∀ (n : ℕ) (S : Type) [MetricSpace S] [CompactSpace S]
    [MeasurableSpace S] [BorelSpace S] (e : S → Fin n → ℂ) (_ : Topology.IsEmbedding e)
    (μ : Measure S) [IsProbabilityMeasure μ] (ζ : S → Circle) (hc : Continuous ζ),
    (∃ u v, ζ u ≠ ζ v) → ∀ h k : S →₁[μ] ℂ,
    let independent := CondIndepFun (given ζ) (mΩ := ‹MeasurableSpace S›) (by exact hc.measurable.comap_le) (h : S → ℂ) (k : S → ℂ) μ
    (independent ↔ ∀ U V : Set ℂ, MeasurableSet U → MeasurableSet V →
      (μ⟦h ⁻¹' U ∩ k ⁻¹' V | given ζ⟧) =ᵐ[μ] fun ω =>
        (μ⟦h ⁻¹' U | given ζ⟧) ω * (μ⟦k ⁻¹' V | given ζ⟧) ω) ∧
    (independent → Integrable (fun ω => h ω * k ω) μ →
      μ[fun ω => h ω * k ω | given ζ] =ᵐ[μ] fun ω =>
        (μ[(h : S → ℂ) | given ζ]) ω * (μ[(k : S → ℂ) | given ζ]) ω) := by
  sorry

end OMA.S_mo_397401
