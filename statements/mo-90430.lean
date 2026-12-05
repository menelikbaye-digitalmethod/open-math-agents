import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# analytic approximation of a non-negative matrix by a sequence of positive matrices

Source: https://mathoverflow.net/questions/90430 (asked in March 2012).
Credit: @yhay81

The question starts from a matrix `L ∈ {0,1}^{n×n}` whose row sums are all `1`, and says:
"It is known that there exists a unique `r × r` principal minor of `L` that is a permutation
matrix for some `r`, `1 ≤ r ≤ n`." Here a principal minor means the principal submatrix
`L[S,S]` for a set `S` of `r` indices, and it is a permutation matrix when there is a
permutation `σ` of `S` with `L i j = 1` if `j = σ i` and `L i j = 0` otherwise (`i, j ∈ S`).

Stated here: that fact, for `n ≥ 1`: there is an `r` with `1 ≤ r ≤ n` such that exactly one
`r`-element set `S` of indices makes `L[S,S]` a permutation matrix. (Uniqueness holds only for
a suitable `r`: for the `2 × 2` identity both `1 × 1` principal submatrices are permutation
matrices.)

Not stated here: the question's actual subject, the rate of convergence of the Perron
eigenvalue and eigenvector of the perturbation `T(k) = L + E(k)` as `k → ∞`.
-/

namespace OMA.S_mo_90430

/-- The principal submatrix `L[S,S]` is a permutation matrix. -/
def IsPermMinor {n : ℕ} (L : Matrix (Fin n) (Fin n) ℕ) (S : Finset (Fin n)) : Prop :=
  ∃ σ : Equiv.Perm S, ∀ i j : S, L i j = if j = σ i then 1 else 0

/-- A `0/1` matrix with all row sums `1` has, for some `1 ≤ r ≤ n`, a unique `r × r` principal
submatrix that is a permutation matrix. -/
theorem main :
    ∀ (n : ℕ) (L : Matrix (Fin n) (Fin n) ℕ), 0 < n →
      (∀ i j, L i j = 0 ∨ L i j = 1) → (∀ i, ∑ j, L i j = 1) →
        ∃ r : ℕ, 1 ≤ r ∧ r ≤ n ∧ ∃! S : Finset (Fin n), S.card = r ∧ IsPermMinor L S := by
  sorry

end OMA.S_mo_90430
