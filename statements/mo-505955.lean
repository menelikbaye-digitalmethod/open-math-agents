import Mathlib

/-!
# Decomposition $PLUP^{-1}$

Source: https://mathoverflow.net/questions/505955
Credit: @faddat

The question: Let `A ∈ M_n(ℂ)`.  If the leading principal minors (namely the determinants of
the top left submatrices) of `A` are non-zero, then there exists a lower triangular matrix `L`
and an upper triangular matrix `U` such that `A = LU`.  This is called the `LU` decomposition.
I am trying to prove the following variation of this decomposition.

Conjecture: Suppose that `A` is invertible.  Then there exists an integer `k ≥ 1` and a
permutation matrix `P` such that `P A^k P⁻¹` admits an `LU` decomposition.

(The asker proves the cases `n = 2` and `n = 3` and asks for a proof for all `n`.)

Formalisation choices.  Matrices are `Matrix (Fin n) (Fin n) ℂ`, with the usual order on the
index type `Fin n`.  `A` invertible is `IsUnit A`.  A permutation matrix is
`Equiv.Perm.permMatrix ℂ σ` for a permutation `σ` of `Fin n`, and `P⁻¹` is the matrix inverse.
As in the question, a matrix `M` admits an `LU` decomposition when `M = L * U` for some lower
triangular `L` (entries above the diagonal vanish: `L i j = 0` for `i < j`) and some upper
triangular `U` (entries below the diagonal vanish: `U i j = 0` for `j < i`).  The statement is
the conjecture, for every `n`.
-/

namespace OMA.S_mo_505955

/-- For every invertible complex matrix `A` there are `k ≥ 1` and a permutation matrix `P` such
that `P A^k P⁻¹ = L U` with `L` lower triangular and `U` upper triangular. -/
theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), IsUnit A →
    ∃ (k : ℕ) (σ : Equiv.Perm (Fin n)), 1 ≤ k ∧
      ∃ L U : Matrix (Fin n) (Fin n) ℂ,
        (∀ i j, i < j → L i j = 0) ∧ (∀ i j, j < i → U i j = 0) ∧
        Equiv.Perm.permMatrix ℂ σ * A ^ k * (Equiv.Perm.permMatrix ℂ σ)⁻¹ = L * U := by
  sorry

end OMA.S_mo_505955
