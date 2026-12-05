import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Real.Basic

/-!
# Subgroups of `O₃` that are the symmetry groups of compact subsets of `ℝ³`

Source: https://mathoverflow.net/questions/412537 (2022).
Credit: @yhay81

The question asks for a classification of the subgroups of `O₃` that are the symmetry groups
of compact subsets of `ℝ³`. A comment notes that these are closed subgroups, but not all closed
subgroups occur: "`SO₃` doesn't occur since it has the same orbits as `O₃`".

That remark is stated here in the form behind it: if a subset `S ⊆ ℝ³` is mapped into itself by
every rotation `A ∈ SO₃`, then it is mapped into itself by every orthogonal `A ∈ O₃`. So no subset
of `ℝ³` (compact or not) has symmetry group exactly `SO₃`. Matrices act on `Fin 3 → ℝ` by
`Matrix.mulVec`.

Not stated here: the classification asked in the question, and the other comments (the
subgroups containing the rotations about an axis, finite subgroups being determined by their
orbits).
-/

namespace OMA.S_mo_412537

/-- A subset of `ℝ³` invariant under `SO₃` is invariant under `O₃`. -/
theorem main :
    ∀ S : Set (Fin 3 → ℝ),
      (∀ A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ x ∈ S, A.mulVec x ∈ S) →
        ∀ A ∈ Matrix.orthogonalGroup (Fin 3) ℝ, ∀ x ∈ S, A.mulVec x ∈ S := by
  sorry

end OMA.S_mo_412537
