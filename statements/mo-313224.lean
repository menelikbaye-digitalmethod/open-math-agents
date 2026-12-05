import Mathlib

/-!
# Sparsest similar matrix

Source: https://mathoverflow.net/questions/313224
Credit: @marcusbuffett

Given a square complex matrix A, which is the sparsest matrix similar to A (fewest nonzero
entries)? The asker guesses that it has to be the Jordan normal form of A. Two matrices
A, C are similar if A = P^(-1) C P for an invertible P.

We state the guess: whenever J is a Jordan normal form similar to A, no matrix similar to A
has fewer nonzero entries than J. A matrix is in Jordan normal form when its only nonzero
entries are on the diagonal and the superdiagonal, every superdiagonal entry is 0 or 1, and a
superdiagonal 1 joins two equal diagonal entries (this describes the block diagonal matrices
of Jordan blocks).
-/

namespace OMA.S_mo_313224

/-- `A = P⁻¹ * C * P` for some invertible `P`. -/
def IsSimilar {n : ℕ} (A C : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ P : (Matrix (Fin n) (Fin n) ℂ)ˣ,
    A = (↑P⁻¹ : Matrix (Fin n) (Fin n) ℂ) * C * (↑P : Matrix (Fin n) (Fin n) ℂ)

/-- `J` is in Jordan normal form. -/
def IsJordanForm {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ i j : Fin n, j ≠ i → j.val ≠ i.val + 1 → J i j = 0) ∧
  (∀ i j : Fin n, j.val = i.val + 1 → J i j = 0 ∨ J i j = 1) ∧
  (∀ i j : Fin n, j.val = i.val + 1 → J i j = 1 → J i i = J j j)

/-- The number of nonzero entries of a matrix. -/
noncomputable def nnz {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℕ :=
  Nat.card {p : Fin n × Fin n // M p.1 p.2 ≠ 0}

/-- The guess: a Jordan normal form of `A` is a sparsest matrix similar to `A`. -/
theorem main : ∀ (n : ℕ) (A J : Matrix (Fin n) (Fin n) ℂ), IsJordanForm J → IsSimilar A J →
    ∀ B : Matrix (Fin n) (Fin n) ℂ, IsSimilar A B → nnz J ≤ nnz B := by
  sorry

end OMA.S_mo_313224
