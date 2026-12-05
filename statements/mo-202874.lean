import Mathlib

/-!
# Unitary matrices related by two-sided diagonal unitary multiplication

Source: https://mathoverflow.net/questions/202874
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Two matrices `U, V ∈ U(N)` are called related if `|U_ij| = |V_ij|` for all `i, j`. The question
says: "It is easy to verify that if `A, B` are diagonal unitary matrices, then `U` and `AUB` are
related."

What is formalized: for every `N`, unitary `U`, and diagonal matrices `A = diag a`, `B = diag b`
that are unitary, the product `A U B` is again unitary and `|(A U B)_ij| = |U_ij|` for all
`i, j` (that is, `U` and `AUB` are related).
What is NOT formalized: the converse for `N ≤ 2`, the failure of the converse for `N ≥ 3`, and
the dimension count / description of the extra symmetry asked about.
-/

namespace OMA.S_mo_202874

theorem main : ∀ (N : ℕ) (a b : Fin N → ℂ) (U : Matrix (Fin N) (Fin N) ℂ),
    U ∈ Matrix.unitaryGroup (Fin N) ℂ →
    Matrix.diagonal a ∈ Matrix.unitaryGroup (Fin N) ℂ →
    Matrix.diagonal b ∈ Matrix.unitaryGroup (Fin N) ℂ →
    (Matrix.diagonal a * U * Matrix.diagonal b ∈ Matrix.unitaryGroup (Fin N) ℂ) ∧
    ∀ i j, ‖(Matrix.diagonal a * U * Matrix.diagonal b) i j‖ = ‖U i j‖ := by
  sorry

end OMA.S_mo_202874
