import Mathlib

/-!
# MathOverflow 452181

Source: https://mathoverflow.net/questions/452181

Is it true that every mixing measure-preserving dynamical system (X, ℬ(X), μ, T),
with X a compact metrisable space and T a continuous map, is "pseudo-3-mixing"
in the sense that for all Borel sets A, B, C,
  μ(A ∩ T⁻ᵏ(B) ∩ T⁻⁽ᵏ⁺ˡ⁾(C)) − μ(A ∩ T⁻ᵏ(B) ∩ T⁻⁽ᵏ⁺ˡ⁺¹⁾(C))
tends to 0 as (k, l) → (∞, ∞)?

Mixing is the usual strong mixing condition, and the limit as (k, l) → (∞, ∞)
is the product filter atTop on ℕ × ℕ. The measure is taken to be a probability
measure, as in the standard setting for mixing dynamical systems (and as in
the μ(A)μ(B) factors appearing later in the source).
-/

open MeasureTheory Filter Topology

namespace OMA.S_mo_452181

variable {X : Type*} [MeasurableSpace X]

/-- Strong mixing of a measure-preserving transformation. -/
def IsMixing (T : X → X) (μ : Measure X) : Prop :=
  ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B →
    Tendsto (fun n : ℕ => (μ (A ∩ T^[n] ⁻¹' B)).toReal)
      atTop (nhds ((μ A).toReal * (μ B).toReal))

/-- The "pseudo-3-mixing" increment from the source. -/
def pseudoThreeMixingIncrement (T : X → X) (μ : Measure X)
    (A B C : Set X) (k l : ℕ) : ℝ :=
  (μ (A ∩ T^[k] ⁻¹' B ∩ T^[k + l] ⁻¹' C)).toReal -
    (μ (A ∩ T^[k] ⁻¹' B ∩ T^[k + l + 1] ⁻¹' C)).toReal

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
      [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (T : X → X),
      Continuous T →
      MeasurePreserving T μ μ →
      IsMixing T μ →
      ∀ ⦃A B C : Set X⦄, MeasurableSet A → MeasurableSet B → MeasurableSet C →
        Tendsto (fun p : ℕ × ℕ => pseudoThreeMixingIncrement T μ A B C p.1 p.2)
          atTop (nhds 0) := by
  sorry

end OMA.S_mo_452181
