import Mathlib

/-! Andrew Eberhard's conjecture in section 4 of arXiv:1806.01163.
The sequence condition is strong exposure by the projection normal.
In a nonzero space this normal defines a genuine supporting hyperplane.
-/
namespace OMA.S_arxiv_1806_01163

open Filter Set
open scoped Topology RealInnerProductSpace

def ExposedProjection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (x p : E) : Prop :=
  p ∈ C ∧ (∀ y ∈ C, dist x p ≤ dist x y) ∧ (Nontrivial E → x ≠ p) ∧
    (∀ y ∈ C, ⟪x - p, y⟫ ≤ ⟪x - p, p⟫) ∧
    ∀ u : ℕ → E, (∀ n, u n ∈ C) →
      Tendsto (fun n => ⟪x - p, u n⟫) atTop (𝓝 ⟪x - p, p⟫) →
      Tendsto u atTop (𝓝 p)

theorem main : ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (A B : Set E), A.Nonempty → B.Nonempty →
    IsCompact A → IsCompact B → Convex ℝ A → Convex ℝ B →
    ∃ x p q : E, ExposedProjection A x p ∧ ExposedProjection B x q := by sorry

end OMA.S_arxiv_1806_01163
