import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Data.Real.Basic

/-!
# Some puzzles about the three conditions in a paper of D.Berend

Source: https://mathoverflow.net/questions/144367
Credit: @yhay81

The question asks, among other things, for a convenient procedure to decide whether two given
non-degenerate matrices (for example in `GL(2, ℝ)` or `GL(3, ℝ)`) commute. A comment on the
question replies: if two non-degenerate matrices commute then they must have the same invariant
subspaces, but the converse is not true in general.

The first half of that comment is stated here, for real `d × d` matrices: if `A, B ∈ GL(d, ℝ)`
commute, then a subspace `W ⊆ ℝ^d` is invariant under `A` if and only if it is invariant under
`B`. It is claimed false (the identity commutes with every matrix).

Not stated here: the converse (same invariant subspaces without commuting), the questions on
Berend's three conditions and on the entropy of a product, and integer matrices.
-/

namespace OMA.S_mo_144367

/-- `W` is invariant under the matrix `M`. -/
def Invariant {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (W : Submodule ℝ (Fin d → ℝ)) : Prop :=
  ∀ v ∈ W, M.mulVec v ∈ W

/-- The comment's claim: commuting invertible matrices have the same invariant subspaces. -/
theorem main :
    ∀ (d : ℕ) (A B : GL (Fin d) ℝ), A * B = B * A →
      ∀ W : Submodule ℝ (Fin d → ℝ),
        (Invariant (A : Matrix (Fin d) (Fin d) ℝ) W ↔ Invariant (B : Matrix (Fin d) (Fin d) ℝ) W) := by
  sorry

end OMA.S_mo_144367
