import Mathlib

/-!
# Nonnegative matrices without a nonnegative Hessenberg form

arXiv 2103.04577 (On the Similarity to Nonnegative and Metzler Hessenberg Forms) asks which
nonnegative matrices are similar to a nonnegative (upper) Hessenberg matrix. The abstract
answers the question for nonnegative matrices negatively in every dimension `n ≥ 3`: there
always exist nonnegative real `n × n` matrices that are not similar to any nonnegative upper
Hessenberg matrix. This file states that theorem.

A matrix `A` is similar to `H` when `A * P = P * H` for an invertible `P`, that is
`H = P⁻¹ * A * P`. A matrix `H` is upper Hessenberg when `H i j = 0` whenever `j + 1 < i`.
-/

namespace OMA.S_arxiv_2103_04577

/-- All entries of the real square matrix `A` are nonnegative. -/
def IsNonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, 0 ≤ A i j

/-- `H` is upper Hessenberg: every entry below the first subdiagonal vanishes. -/
def IsUpperHessenberg {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, (j : ℕ) + 1 < (i : ℕ) → H i j = 0

/-- `A` is similar over the reals to a nonnegative upper Hessenberg matrix. -/
def SimilarToNonnegHessenberg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ P H : Matrix (Fin n) (Fin n) ℝ,
    IsUnit P ∧ A * P = P * H ∧ IsNonneg H ∧ IsUpperHessenberg H

/-- For every dimension `n ≥ 3` there is a nonnegative real `n × n` matrix that is not similar
to any nonnegative upper Hessenberg matrix. -/
theorem main : ∀ n : ℕ, 3 ≤ n →
    ∃ A : Matrix (Fin n) (Fin n) ℝ, IsNonneg A ∧ ¬ SimilarToNonnegHessenberg A := by
  sorry

end OMA.S_arxiv_2103_04577
