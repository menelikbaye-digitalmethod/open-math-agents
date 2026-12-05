import Mathlib

/-!
# OEIS A087982: Kräuter's conjecture on the maximal permanent of a nonsingular (±1)-matrix

Source: https://oeis.org/A087982
`a(n)` is the maximal permanent of a nonsingular `n × n` (+1,-1)-matrix (offset 1, terms
1, 0, 2, 8, 24, 128). Conjecture (Kräuter and Seifter, as quoted in the entry, which cites their
1984 paper in Linear and Multilinear Algebra 15): for `n ≥ 5` the maximal permanent of a
nonsingular `n × n` (+1,-1)-matrix is attained by a matrix with exactly `n - 1` entries `-1` on the
diagonal (compare A087981, the permanent of the matrix with exactly `n - 1` diagonal entries `-1`
and `1` everywhere else). The entry notes (Sergei Shteiner, Jan 21 2020) that this was proved by
Budrevich and Guterman (arXiv:1810.04439, 2018), who credit the conjecture to Kräuter (1985).

Conventions. As in A087981, the extremal matrix `A_n` has `-1` at the diagonal positions `(i, i)`
with `i < n - 1` and `1` everywhere else; which `n - 1` diagonal positions carry the `-1` does not
matter, since permuting rows and columns by the same permutation preserves the permanent.
Matrices have integer entries, and nonsingular means nonzero determinant (the same as invertible
over `ℚ` or `ℝ`). `main` says that `per(A_n)` is the greatest permanent of a nonsingular
(±1)-matrix. The matrix `A_n` is itself admissible because its determinant is `(-2)^(n-1)`.
Budrevich and Guterman state the bound for `|per(A)|`; the maximum is the same, since negating
one row changes the sign of the permanent and keeps the matrix a nonsingular (±1)-matrix.
`Matrix.permanent` is Mathlib's permanent. The definitions give `per(A_5) = 24` and
`per(A_6) = 128`, and an exhaustive search gives the maxima 1, 0, 2, 8, 24 for `n = 1, ..., 5`.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a087982

/-- The `n × n` matrix with `-1` at the first `n - 1` diagonal positions and `1` elsewhere. -/
def kraeuterMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if i = j ∧ i.val + 1 < n then -1 else 1

theorem main :
    ∀ n : ℕ, 5 ≤ n →
      IsGreatest
        {p : ℤ | ∃ A : Matrix (Fin n) (Fin n) ℤ,
          (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A.det ≠ 0 ∧ A.permanent = p}
        (kraeuterMatrix n).permanent := by
  sorry

end OMA.S_oeis_a087982
