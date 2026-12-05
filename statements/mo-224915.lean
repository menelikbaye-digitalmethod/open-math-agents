import Mathlib

/-!
# Uniqueness of the reduced rank QR decomposition with positive diagonal

Source: https://mathoverflow.net/questions/224915

The question (MathOverflow 224915): let `A` be an `n × n` real symmetric positive semidefinite
matrix of rank `r`, and consider the rank reduced QR decomposition `A = Q R` with
`Q ∈ ℝ^{n × r}` having orthonormal columns and `R ∈ ℝ^{r × n}` upper triangular. In full rank
the decomposition is unique when the diagonal of `R` is positive. The question asks:
  are there any assumptions on R that lead to the uniqueness of the decomposition when r < n?
  For example, what if the diagonal of R has to be positive and sorted?

What is stated: the suggested assumption works, even without sorting. If `A = Q R = Q' R'`
where `Qᵀ Q = Q'ᵀ Q' = 1` (orthonormal columns) and `R`, `R'` are `r × n` upper triangular
(`R i j = 0` for `j < i`) with positive diagonal entries `R i i`, then `Q = Q'` and `R = R'`.
Requiring in addition that the diagonal be sorted only adds hypotheses, so that variant follows.

Reading choices:
* Matrices are indexed by `Fin n` and `Fin r`; the diagonal of the `r × n` matrix `R` is the set
  of entries `R i j` with `j = i` as natural numbers.
* Orthonormal columns is `Qᵀ * Q = 1`. The hypotheses on `A` (symmetric, positive semidefinite,
  rank `r`) are kept exactly as in the question, `A.rank` being the rank of `A`.
* Existence of such a decomposition is not claimed (for instance it fails when the first column
  of `A` is zero); only uniqueness is stated, as asked.

Where it is settled: answer 225111 (score 1) says the reduced decomposition is unique when `R`
is in row echelon form with positive leading entries, by the same proof as the full rank case;
an upper triangular `R` with positive diagonal is such a matrix. The April 2024 Stack Exchange
data dump was used, so later answers were not seen.
-/

namespace OMA.S_mo_224915

open Matrix

/-- `R` is upper triangular (as an `r × n` matrix) with positive diagonal entries. -/
def UpperPosDiag {r n : ℕ} (R : Matrix (Fin r) (Fin n) ℝ) : Prop :=
  (∀ i j, j.val < i.val → R i j = 0) ∧ (∀ i j, j.val = i.val → 0 < R i j)

/-- Uniqueness of the rank reduced QR decomposition when `R` has positive diagonal. -/
theorem main : ∀ (n r : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.IsSymm → A.PosSemidef →
    A.rank = r → ∀ (Q Q' : Matrix (Fin n) (Fin r) ℝ) (R R' : Matrix (Fin r) (Fin n) ℝ),
      Qᵀ * Q = 1 → Q'ᵀ * Q' = 1 → A = Q * R → A = Q' * R' →
      UpperPosDiag R → UpperPosDiag R' → Q = Q' ∧ R = R' := by
  sorry

end OMA.S_mo_224915
