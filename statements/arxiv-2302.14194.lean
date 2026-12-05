import Mathlib

namespace OMA.S_arxiv_2302_14194

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Theorem 2.1 of Martin Winter, *Rigidity, Tensegrity and Reconstruction of
Polytopes under Metric Constraints*, arXiv:2302.14194. Two full-dimensional simplices
are congruent when the second contains the origin in its interior, its edges are
no longer, and its vertex distances from the origin are no shorter. -/
theorem main :
    ∀ (d : ℕ) (p q : AffineBasis (Fin (d + 1)) ℝ (Space d)),
      0 ∈ interior (convexHull ℝ (Set.range q)) →
      (∀ i j, dist (q i) (q j) ≤ dist (p i) (p j)) →
      (∀ i, dist (p i) 0 ≤ dist (q i) 0) →
      ∃ e : Space d ≃ Space d, Isometry e ∧ ∀ i, e (p i) = q i := by
  sorry

end OMA.S_arxiv_2302_14194
