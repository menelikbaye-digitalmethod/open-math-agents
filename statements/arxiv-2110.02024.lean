import Mathlib

/-!
# Alternating sign matrices of finite multiplicative order

Source: https://arxiv.org/abs/2110.02024 (Cian O’Brien, Rachel Quinlan), abstract and
Section 4.1.

Abstract of the source: We investigate alternating sign matrices that are not permutation
matrices, but have finite order in a general linear group. We classify all such examples of the
form `P + T`, where `P` is a permutation matrix and `T` has four non-zero entries, forming a
square with entries `1` and `-1` in each row and column. We show that the multiplicative orders
of these matrices do not always coincide with those of permutation matrices of the same size.
We pose the problem of identifying finite subgroups of general linear groups that are generated
by alternating sign matrices.

Result of the source formalized here: the multiplicative orders of alternating sign matrices of
finite order do not always coincide with those of permutation matrices of the same size, that is,
there is an `n × n` alternating sign matrix of finite multiplicative order whose order is not the
order of any `n × n` permutation matrix. (The source exhibits `10 × 10` examples of orders `40`
and `60`.)

Formalization notes:
* Matrices have integer entries and rows and columns indexed by `Fin n`; the multiplicative order
  is `orderOf` in the monoid `Matrix (Fin n) (Fin n) ℤ`, and `IsOfFinOrder A` says it is finite.
* `IsASM A`: every entry is `-1`, `0` or `1`, every row and every column sums to `1`, and every
  initial segment of every row and of every column sums to `0` or `1`. Together these say that
  in each row and column the non-zero entries alternate in sign, starting and ending with `1`.
* The permutation matrix of `σ` is Mathlib's `σ.permMatrix ℤ`.
* The classification of `P + T` matrices of finite order is not asserted here.
-/

namespace OMA.S_arxiv_2110_02024

/-- `A` is an alternating sign matrix. -/
def IsASM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1) ∧
  (∀ i, ∑ j, A i j = 1) ∧ (∀ j, ∑ i, A i j = 1) ∧
  (∀ i k : Fin n, (∑ j ∈ Finset.Iic k, A i j) = 0 ∨ (∑ j ∈ Finset.Iic k, A i j) = 1) ∧
  (∀ j k : Fin n, (∑ i ∈ Finset.Iic k, A i j) = 0 ∨ (∑ i ∈ Finset.Iic k, A i j) = 1)

/-- Some alternating sign matrix of finite multiplicative order has an order that no permutation
matrix of the same size has. -/
theorem main :
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), IsASM A ∧ IsOfFinOrder A ∧
      ∀ σ : Equiv.Perm (Fin n), orderOf (σ.permMatrix ℤ) ≠ orderOf A := by
  sorry

end OMA.S_arxiv_2110_02024
