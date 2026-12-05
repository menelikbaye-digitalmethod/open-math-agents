import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Basic

/-!
# Are all characteristic classes of `G`-bundles captured by finite subgroups?

Source: https://mathoverflow.net/questions/496974
Credit: @yhay81

The question asks whether all characteristic classes of principal `G`-bundles are detected on
flat bundles, and asks about the example of `SO(3)`. A comment suggests taking a cyclic
subgroup `F` of order two in `SO(3)`, and says: since the only involution in `SU(2)` is the
central one, the preimage `F̃` of `F` in `SU(2)` is cyclic of order four.

The side fact used there is stated here: every `A ∈ SU(2)` with `A^2 = 1` is `1` or `-1`
(so `-1` is the only element of order two). `SU(2)` is
`Matrix.specialUnitaryGroup (Fin 2) ℂ`, the unitary `2 × 2` complex matrices of determinant `1`.

Not stated here: the conclusion about `F̃`, the claims about the second Stiefel-Whitney class
`w_2` and the Bockstein map, and the question itself.
-/

namespace OMA.S_mo_496974

/-- The only involutions in `SU(2)` are `±1`. -/
theorem main :
    ∀ A : Matrix (Fin 2) (Fin 2) ℂ, A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ → A * A = 1 →
      A = 1 ∨ A = -1 := by
  sorry

end OMA.S_mo_496974
