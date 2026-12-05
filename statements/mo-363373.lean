import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# A lattice with Monster group symmetries

Source: https://mathoverflow.net/questions/363373
Credit: @yhay81

The question quotes a book excerpt on the Monster group and a lattice in dimension 196883,
which contains the side remark: "the simple group `A_5` has a faithful three-dimensional
representation, but there is no lattice in `ℝ^3` with an (orientation-preserving) point
symmetry group isomorphic to `A_5`."

The second half of that remark is stated here, in the usual integral form. A lattice
`Λ = ℤ b_1 + ℤ b_2 + ℤ b_3` in `ℝ^3` has a basis `b`, and in that basis every linear symmetry
of `Λ` (a linear map sending `Λ` onto `Λ`) has an integer matrix with integer inverse. So the
point symmetry group of `Λ`, orientation-preserving or not, is isomorphic to a subgroup of
`GL(3, ℤ)`. The statement says that `A_5` (the alternating group on 5 letters) does not embed
in `GL(3, ℤ)` at all, which gives the remark for every lattice in `ℝ^3`.

Not stated here: the faithful three-dimensional real representation of `A_5`, and the
question's own questions on the Monster lattice and the Griess algebra.
-/

namespace OMA.S_mo_363373

/-- There is no injective group homomorphism from `A_5` to `GL(3, ℤ)`. -/
theorem main :
    ¬ ∃ f : alternatingGroup (Fin 5) →* Matrix.GeneralLinearGroup (Fin 3) ℤ,
      Function.Injective f := by
  sorry

end OMA.S_mo_363373
