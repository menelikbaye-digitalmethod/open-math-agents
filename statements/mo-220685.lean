import Mathlib

/-!
# Perron vectors before and after row normalization

Source: https://mathoverflow.net/questions/220685
Credit: @marcusbuffett

Any prescribed pair of strictly positive probability vectors occurs. For a strictly positive matrix, a strictly positive normalized left eigenvector is its Perron vector by the Perron–Frobenius theorem. Dividing each entry by its row sum implements the diagonal scaling in the question.
-/

namespace OMA.S_mo_220685

noncomputable def normalizeRows {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => A i j / ∑ k, A i k

theorem main : ∀ (n : ℕ) (x y : Fin n → ℝ),
    (∀ i, 0 < x i) → (∑ i, x i) = 1 →
    (∀ i, 0 < y i) → (∑ i, y i) = 1 →
    ∃ (A : Matrix (Fin n) (Fin n) ℝ) (r : ℝ),
      (∀ i j, 0 < A i j) ∧ 0 < r ∧
      (∀ j, ∑ i, x i * A i j = r * x j) ∧
      (∀ j, ∑ i, y i * normalizeRows A i j = y j) := by sorry

end OMA.S_mo_220685
