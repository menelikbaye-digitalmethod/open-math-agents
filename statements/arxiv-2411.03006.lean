import Mathlib

open scoped Pointwise

namespace OMA.S_arxiv_2411_03006

def IsPolytope {d : ℕ} (P : Set (Fin d → ℝ)) : Prop :=
  ∃ vertices : Finset (Fin d → ℝ), P = convexHull ℝ (vertices : Set (Fin d → ℝ))

/-- Proposition 4.3 of Christoph Hertrich and Georg Loho, *Neural Networks
and (Virtual) Extended Formulations* (https://arxiv.org/abs/2411.03006).
A unique maximizer of a linear objective on a Minkowski sum of polytopes
determines unique maximizers on the two summands by subtraction. -/
theorem main :
    ∀ (d : ℕ) (P Q R : Set (Fin d → ℝ)), IsPolytope P → IsPolytope Q → IsPolytope R →
      P + Q = R → ∀ (c : (Fin d → ℝ) →ₗ[ℝ] ℝ) (xR : Fin d → ℝ),
        xR ∈ R → IsMaxOn c R xR →
        (∀ z ∈ R, IsMaxOn c R z → z = xR) →
        ∃ xP ∈ P, ∃ xQ ∈ Q,
          IsMaxOn c P xP ∧ IsMaxOn c Q xQ ∧
          (∀ z ∈ P, IsMaxOn c P z → z = xP) ∧
          (∀ z ∈ Q, IsMaxOn c Q z → z = xQ) ∧ xP = xR - xQ := by
  sorry

end OMA.S_arxiv_2411_03006
