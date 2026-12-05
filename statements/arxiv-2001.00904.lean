import Mathlib

/-!
# Interval decomposition of the positivity set

Ahmed El Alaoui, Andrea Montanari, and Mark Sellke,
*Optimization of Mean-field Spin Glasses*, Lemma 6.9.
https://arxiv.org/abs/2001.00904

The set of times in [0, 1) at which the right-continuous function γ is positive
is a countable disjoint union of nondegenerate intervals. Each component
includes or excludes its left endpoint and excludes its right endpoint.
Only right continuity is used from the assumptions on γ.
-/

namespace OMA.S_arxiv_2001_00904

open Set

theorem main :
    ∀ (γ : ℝ → ℝ),
      (∀ x ∈ Ico (0 : ℝ) 1, ContinuousWithinAt γ (Ici x) x) →
      ∃ (A : Set ℝ) (_ : Countable A) (J : A → Set ℝ),
        (Pairwise fun i j => Disjoint (J i) (J j)) ∧
        (∀ i, ∃ a b : ℝ, a < b ∧ (J i = Ioo a b ∨ J i = Ico a b)) ∧
        {x ∈ Ico (0 : ℝ) 1 | 0 < γ x} = ⋃ i, J i := by
  sorry

end OMA.S_arxiv_2001_00904
