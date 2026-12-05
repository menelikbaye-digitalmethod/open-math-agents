import Mathlib

namespace OMA.S_mo_136541

open MeasureTheory
open scoped ENNReal NNReal

/-- Local harmonicity for a discrete transition row. The expectation is
required to exist, including for unbounded functions and infinite state spaces. -/
def locallyHarmonic {T : Type} (q : PMF T) (t : T) (f : T → ℝ) : Prop :=
  letI : MeasurableSpace T := ⊤
  Integrable f q.toMeasure ∧ (∫ u, f u ∂q.toMeasure) = f t

/-- The two transition measures agree up to a nonnegative scale away from
the current state. The holding probabilities may differ. -/
def proportionalAway {T : Type} (p q : PMF T) (t : T) : Prop :=
  letI : MeasurableSpace T := ⊤
  ∃ c : ℝ≥0, p.toMeasure.restrict ({t}ᶜ : Set T) =
    (c : ℝ≥0∞) • q.toMeasure.restrict ({t}ᶜ : Set T)

/-- A necessary and sufficient condition for a map of discrete state spaces
to pull back every locally harmonic function. The pushforward transition
row out of each source state must be proportional off the diagonal. -/
theorem main : ∀ (S T : Type) (P : S → PMF S) (Q : T → PMF T) (φ : S → T),
    (∀ (s : S) (f : T → ℝ),
      locallyHarmonic (Q (φ s)) (φ s) f →
      locallyHarmonic (P s) s (f ∘ φ)) ↔
    ∀ s : S, proportionalAway ((P s).map φ) (Q (φ s)) (φ s) := by
  sorry

end OMA.S_mo_136541
