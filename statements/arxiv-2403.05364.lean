import Mathlib

namespace OMA.S_arxiv_2403_05364

open scoped BigOperators

private abbrev Faces (n : ℕ) := Finset (Finset (Fin n))

private def downwardClosed {n : ℕ} (X : Faces n) : Prop :=
  ∀ A ∈ X, ∀ B ⊆ A, B ∈ X

/-- Geometric realization in the standard simplex with barycentric
coordinates indexed by the ambient vertices. -/
private def realization {n : ℕ} (X : Faces n) : Set (Fin n → ℝ) :=
  {p | (∀ v, 0 ≤ p v) ∧ (∑ v, p v) = 1 ∧
    ∃ A ∈ X, ∀ v ∉ A, p v = 0}

private def containsSphere {n : ℕ} (X : Faces n) (d : ℕ) : Prop :=
  ∃ Y : Faces n, Y ⊆ X ∧ downwardClosed Y ∧
    Nonempty (↥(realization Y) ≃ₜ
      ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))

/-- Newman and Pavelka, arXiv:2403.05364, the upper-bound conjecture
in Question 12 (https://arxiv.org/abs/2403.05364).
The number of top-dimensional faces of an n-vertex pure d-complex
with no spherical subcomplex is bounded by a dimension-dependent
constant times the power of n in the conjecture. -/
theorem main :
    ∀ d : ℕ, 2 ≤ d →
      ∃ (C : ℝ) (N : ℕ), 0 < C ∧
        ∀ n : ℕ, N ≤ n → ∀ X : Faces n,
          downwardClosed X →
          (∀ v : Fin n, {v} ∈ X) →
          (∀ A ∈ X, ∃ F ∈ X, A ⊆ F ∧ F.card = d + 1) →
          ¬ containsSphere X d →
          ((X.filter fun A => A.card = d + 1).card : ℝ) ≤
            C * (n : ℝ) ^ ((d : ℝ) + 1 - ((d : ℝ) + 1) / ((2 : ℝ) ^ (d + 1) - 2)) := by
  sorry

end OMA.S_arxiv_2403_05364
