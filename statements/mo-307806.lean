import Mathlib

/-!
# Cadlag and adapted (usual conditions assumed) imply progressively measurable?

Source: https://mathoverflow.net/questions/307806
Credit: @thomasfredrickson

The question (title and body): if the filtration (F_t)_{t >= 0} satisfies the usual conditions
and a cadlag process X is adapted to it, is X progressively measurable? Here, as the asker
stresses, a cadlag process is one for which ALMOST every sample path is cadlag (the case where
every path is cadlag is the asker's own argument).

`main` is the negation of this implication: it is not true that every process with almost
every path cadlag, adapted to a filtration satisfying the usual conditions, is progressively
measurable.

Formalization notes:
- Time is `ℝ≥0` with its Borel sigma-algebra; the process takes real values.
- (Ω, m, P) is a probability space and `ℱ : Filtration ℝ≥0 m`, so every F_t is contained in m.
- Usual conditions: F_0 contains every P-null set (every s with P s = 0, P being the outer
  measure, i.e. every subset of a measurable null set; this also makes m complete), and the
  filtration is right-continuous, F_t = ⋂_{s > t} F_s (Mathlib's `Filtration.IsRightContinuous`).
- A path g : ℝ≥0 → ℝ is cadlag if at every t it is right-continuous and has a left limit.
- Adapted is Mathlib's `Adapted` (each X_t is F_t-measurable); progressively measurable is
  Mathlib's `IsProgressive`: for each t, (s, ω) ↦ X_s(ω) on [0, t] × Ω is
  B([0, t]) ⊗ F_t-measurable.
-/

namespace OMA.S_mo_307806

open MeasureTheory Filter Topology NNReal

/-- The usual conditions: `F₀` contains all `P`-null sets, and the filtration is
right-continuous. -/
def UsualConditions {Ω : Type} {m : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℝ≥0 m) : Prop :=
  (∀ s : Set Ω, P s = 0 → MeasurableSet[ℱ 0] s) ∧ ℱ.IsRightContinuous

/-- A path is cadlag: right-continuous with left limits at every time. -/
def IsCadlag (g : ℝ≥0 → ℝ) : Prop :=
  ∀ t : ℝ≥0, ContinuousWithinAt g (Set.Ici t) t ∧ ∃ l : ℝ, Tendsto g (𝓝[<] t) (𝓝 l)

theorem main : ¬ (∀ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ),
    UsualConditions P ℱ → Adapted ℱ X → (∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) →
    IsProgressive ℱ X) := by
  sorry

end OMA.S_mo_307806
