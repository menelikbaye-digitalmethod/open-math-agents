import Mathlib

namespace OMA.S_mo_426481

open MeasureTheory
open scoped ENNReal NNReal

def HasNet {X : Type*} [MeasurableSpace X] (Q : Measure X) (r ε : ℝ≥0∞)
    (F : Set (X → ℝ)) (n : ℕ) : Prop :=
  ∃ c : Fin n → X → ℝ, (∀ i, MemLp (c i) r Q) ∧
    ∀ f ∈ F, ∃ i, eLpNorm (f - c i) r Q ≤ ε

noncomputable def covering {X : Type*} [MeasurableSpace X] (Q : Measure X) (r ε : ℝ≥0∞)
    (F : Set (X → ℝ)) : ℕ∞ := by
  classical
  exact if h : ∃ n, HasNet Q r ε F n then (Nat.find h : ℕ∞) else ⊤

theorem main : ∀ (X : Type*) [MeasurableSpace X] (Q : Measure X) [IsProbabilityMeasure Q]
    (r : ℝ≥0∞), 1 ≤ r → ∀ (ε : ℝ≥0), 0 < ε → ∀ F G : Set (X → ℝ),
    (∀ f ∈ F, Measurable f ∧ ∀ x, |f x| ≤ 1) →
    (∀ g ∈ G, Measurable g ∧ ∀ x, |g x| ≤ 1) →
    covering Q r (2 * ε) (Set.image2 (· * ·) F G) ≤
      covering Q r ε F * covering Q r ε G := by
  sorry

end OMA.S_mo_426481
