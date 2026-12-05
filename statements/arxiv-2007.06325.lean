import Mathlib

open scoped Pointwise

namespace OMA.S_arxiv_2007_06325

/-- A point covers a vertex when it can replace that vertex while retaining it
in the generated convex hull. -/
def Covers {E : Type*} [AddCommGroup E] [Module ℝ E] (U : Finset E) (u v : E) : Prop :=
  u ∈ convexHull ℝ (insert v ((U : Set E) \ {u}))

/-- Proposition 2 of Andreas Löhne, *Approximate Vertex Enumeration*
(https://arxiv.org/abs/2007.06325). A finite set is an approximate vertex
representation of the polytope if and only if its points lie in the dilated
polytope and its convex hull contains a covering point for every vertex. The
finite set `U` lists the vertices of the input polytope. -/
theorem main :
    ∀ (n : ℕ) (U V : Finset (EuclideanSpace ℝ (Fin n))) (ε : ℝ), 0 ≤ ε →
      (∀ u ∈ U, u ∉ convexHull ℝ ((U : Set _) \ {u})) →
      let P := convexHull ℝ (U : Set (EuclideanSpace ℝ (Fin n)))
      let Q := convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n)))
      (P ⊆ Q ∧ Q ⊆ (1 + ε) • P) ↔
        ((V : Set (EuclideanSpace ℝ (Fin n))) ⊆ (1 + ε) • P ∧
          ∀ u ∈ U, ∃ v ∈ Q, Covers U u v) := by
  sorry

end OMA.S_arxiv_2007_06325
