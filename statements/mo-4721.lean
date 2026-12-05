import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Order

/-!
# Trace formulations for subspaces of Hermitian matrices

Source: https://mathoverflow.net/questions/4721

The question gives two equivalent trace conditions in its characterization for one
eigenvalue of each sign. The subspace has a positive definite trace-orthogonal
matrix exactly when a common change of basis makes the trace of every Hermitian
form in the subspace vanish. The matrix of a Hermitian form in the new basis
is obtained by congruence.
-/

namespace OMA.S_mo_4721

open Matrix
open scoped ComplexOrder

theorem main : ∀ (n : ℕ) (H : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)),
    (∀ A ∈ H, A.IsHermitian) →
    ((∃ B : Matrix (Fin n) (Fin n) ℂ, B.PosDef ∧ ∀ A ∈ H, (A * B).trace = 0) ↔
      ∃ S : Matrix (Fin n) (Fin n) ℂ, IsUnit S ∧ ∀ A ∈ H, (Sᴴ * A * S).trace = 0) := by
  sorry

end OMA.S_mo_4721
