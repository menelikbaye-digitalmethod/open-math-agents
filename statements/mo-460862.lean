import Mathlib

/-!
# Sparse unimodular matrices as short products of small elementary matrices

Source: https://mathoverflow.net/questions/460862
Credit: @petepp2

For constants `A, B > 0`, are there `C, D > 0` such that every `M ∈ SL_n(ℤ)` with at most `A n`
nonzero entries, all of absolute value `< B`, is a product of at most `C n` elementary matrices
`I + c E_{ij}` (`i ≠ j`) with `c ∈ ℤ`, `|c| < D`? The poser suspects this may be too optimistic.

Determinant `-1` cannot be reached by transvections, so we restrict to `SL_n(ℤ)`. We state the
positive form.
-/

namespace OMA.S_mo_460862

/-- MathOverflow 460862: sparse matrices in `SL_n(ℤ)` with bounded entries are products of `O(n)`
bounded elementary matrices. -/
theorem main : ∀ A B : ℝ, 0 < A → 0 < B → ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ), 1 ≤ n → M.det = 1 →
      ((Finset.univ.filter fun p : Fin n × Fin n => M p.1 p.2 ≠ 0).card : ℝ) ≤ A * n →
      (∀ i j, (|M i j| : ℝ) < B) →
      ∃ l : List (Fin n × Fin n × ℤ), (l.length : ℝ) ≤ C * n ∧
        (∀ t ∈ l, t.1 ≠ t.2.1 ∧ (|t.2.2| : ℝ) < D) ∧
        M = (l.map fun t => Matrix.transvection t.1 t.2.1 t.2.2).prod := by
  sorry

end OMA.S_mo_460862
