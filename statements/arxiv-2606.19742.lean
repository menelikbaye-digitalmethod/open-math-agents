import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2606_19742

abbrev FaceFamily (n : ℕ) := Finset (Finset (Fin n))

def IsSimplicial {n : ℕ} (X : FaceFamily n) : Prop :=
  ∀ b ∈ X, ∀ a : Finset (Fin n), a ⊆ b → a ∈ X

abbrev Faces {n : ℕ} (X : FaceFamily n) (size : ℕ) :=
  {a : Finset (Fin n) // a ∈ X ∧ a.card = size}

noncomputable def boundaryMatrix {n : ℕ} (X : FaceFamily n) (k : ℕ) :
    Matrix (Faces X k) (Faces X (k + 1)) ℝ := by
  classical
  exact fun a b =>
    if a.val ⊆ b.val then
      ∑ v ∈ b.val.filter (fun v => v ∉ a.val),
        (-1 : ℝ) ^ (b.val.filter (fun u => u < v)).card
    else 0

noncomputable def boundaryNorm {n : ℕ} (X : FaceFamily n) (k : ℕ) : ℝ := by
  classical
  letI := Fintype.ofFinite (Faces X k)
  letI := Fintype.ofFinite (Faces X (k + 1))
  let B : EuclideanSpace ℝ (Faces X (k + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Faces X k) :=
    Matrix.toEuclideanLin (boundaryMatrix X k)
  exact ‖B.toContinuousLinearMap‖

/-- Conjecture 1.1 on the largest singular values of consecutive simplicial boundaries. -/
theorem main :
    ∀ (n : ℕ) (X : FaceFamily n), IsSimplicial X →
      ∀ k : ℕ, 1 ≤ k → boundaryNorm X (k + 1) ≤ boundaryNorm X k := by
  sorry

end OMA.S_arxiv_2606_19742
