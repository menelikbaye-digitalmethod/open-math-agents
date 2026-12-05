import Mathlib

/-! # What are desirable properties that data should satisfy to reasonably use the dynamic mode decomposition?
https://mathoverflow.net/questions/404604 -/
namespace OMA.S_mo_404604

/-- Exact linear consistency and a criterion for uniform accuracy of a truncated fit.
For truncated SVD, `G` is the inverse on the retained singular modes and `P = XG`
is the orthogonal projection onto the retained left singular subspace. We only
need idempotence and contractivity of its complementary projection. -/
theorem main : ∀ (n m : ℕ) (z : Fin (m+1) → EuclideanSpace ℝ (Fin n)),
    let X : (Fin m → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      ∑ i : Fin m, (LinearMap.proj i).smulRight (z i.castSucc)
    let Y : (Fin m → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      ∑ i : Fin m, (LinearMap.proj i).smulRight (z i.succ)
    ((∃ A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ i : Fin m, A (z i.castSucc) = z i.succ) ↔ X.ker ≤ Y.ker) ∧
    (∀ (A P : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
        (G : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin m → ℝ)),
      (∀ i : Fin m, A (z i.castSucc) = z i.succ) →
      X.comp G = P → P.comp P = P → (∀ u, ‖u - P u‖ ≤ ‖u‖) →
      Y.comp G = A.comp P ∧
      ∀ ε : ℝ, 0 ≤ ε →
        ((∀ u, ‖A u - (Y.comp G) u‖ ≤ ε * ‖u‖) ↔
          ∀ u ∈ P.ker, ‖A u‖ ≤ ε * ‖u‖)) := by
  sorry

end OMA.S_mo_404604
