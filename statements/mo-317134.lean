import Mathlib

/-! # Topological approach to create a space between clouds
Source: https://mathoverflow.net/questions/317134
For nonempty compact clouds in any finite-dimensional Euclidean space, the distance-ratio graph is an embedding separating the clouds by any prescribed positive gap if and only if the clouds are disjoint. -/
namespace OMA.S_mo_317134

theorem main : ∀ (n : ℕ) (A B : Set (EuclideanSpace ℝ (Fin n))),
    IsCompact A → IsCompact B → A.Nonempty → B.Nonempty →
    ∀ R : ℝ, 0 < R →
    (Disjoint A B ↔
      let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) × ℝ :=
        fun x => (x, R * (Metric.infDist x A / (Metric.infDist x A + Metric.infDist x B)))
      Topology.IsEmbedding F ∧
      (∀ x ∈ A, (F x).2 = 0) ∧
      (∀ y ∈ B, (F y).2 = R) ∧
      (∀ x ∈ A, ∀ y ∈ B, R ≤ dist (F x) (F y))) := by sorry

end OMA.S_mo_317134
