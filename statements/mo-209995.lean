import Mathlib

/-!
The probability that at least k of n events occur is at most the sum of
the single-event probabilities divided by k when k is positive. For k ≥ 2
it is also at most the sum of the ordered pair-intersection probabilities
divided by k(k − 1). Substituting upper bounds α and α² gives the two
explicit estimates below, stated after multiplying by their denominators.

Source: https://mathoverflow.net/questions/209995
-/

namespace OMA.S_mo_209995

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable def hits {Ω : Type*} {n : ℕ} (A : Fin n → Set Ω) (x : Ω) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => x ∈ A i

theorem main : ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n k : ℕ) (A : Fin n → Set Ω), (∀ i, MeasurableSet (A i)) →
    ∀ (α : ℝ≥0∞), (∀ i, μ (A i) ≤ α) →
    (∀ i j, i ≠ j → μ (A i ∩ A j) ≤ α ^ 2) →
    let S := {x | k ≤ (hits A x).card}
    (k : ℝ≥0∞) * μ S ≤ (n : ℝ≥0∞) * α ∧
    (2 ≤ k → ((k * (k - 1) : ℕ) : ℝ≥0∞) * μ S ≤
      ((n * (n - 1) : ℕ) : ℝ≥0∞) * α ^ 2) := by sorry

end OMA.S_mo_209995
