import Mathlib

/-!
# Exact row sparsification by an orthogonal change of coordinates

Source: https://mathoverflow.net/questions/479400

For structured sparsity obtained by zeroing whole rows, an orthogonal
change of coordinates can leave at most the first k rows nonzero
exactly when the original matrix has rank at most k. Applying the
inverse change of coordinates before any downstream linear map
preserves the original product exactly.
-/

namespace OMA.S_mo_479400

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem main : ∀ (m n k : ℕ) (W : Space n →ₗ[ℝ] Space m), k ≤ m →
    (Module.finrank ℝ (LinearMap.range W) ≤ k ↔
      ∃ P : Space m ≃ₗᵢ[ℝ] Space m,
        (∀ x (i : Fin m), k ≤ i.val → (P.symm (W x)) i = 0) ∧
        (∀ (X : Space m →ₗ[ℝ] Space m) x, X (P (P.symm (W x))) = X (W x))) := by
  sorry

end OMA.S_mo_479400
