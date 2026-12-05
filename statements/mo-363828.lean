import Mathlib

/-!
# Finding non-zero elements with $x^*x\leq\frac{1}{n}$
[Source](https://mathoverflow.net/questions/363828)
-/

namespace OMA.S_mo_363828

/-- The positive cone $A_+ = \{\sum_{i=1}^k a_i^* a_i : a_i \in A, k \in \mathbb{N}\}$
of a *-ring $A$. -/
def positiveCone (A : Type*) [Semiring A] [Star A] : Set A :=
  { y : A | ∃ (k : ℕ) (f : Fin k → A), y = ∑ i, star (f i) * f i }

theorem main :
    ∀ (A : Type*) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
      [StarRing A] [StarModule ℂ A] [ContinuousStar A],
      Ring.jacobson A ≠ ⊥ →
      ∃ x : A, x ≠ 0 ∧ ∀ n : ℕ, 1 - (n : A) * (star x * x) ∈ positiveCone A := by
  sorry

end OMA.S_mo_363828
