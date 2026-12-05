import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.GroupTheory.Perm.Basic

/-!
# Calculating presentations for the normal subgroup of a semidirect product

Source: https://mathoverflow.net/questions/20814
Credit: @yhay81

The question asks for a practical way to compute a presentation of the normal subgroup `N` of
a split extension `1 → N → G → H → 1`. Its edit gives as an example `G = PSL_2(ℤ)` and
`H = PSL_2(ℤ/2ℤ)`, saying that the reduction map `PSL_2(ℤ) → PSL_2(ℤ/2ℤ)` splits. A comment
doubts that the splitting exists; the reply insists that it does, and that the splitting
consists of the six linear fractional transformations preserving `{0, 1, ∞}`. A later comment
notes that half of those have determinant `-1`.

A splitting would be an injective homomorphism from `PSL_2(ℤ/2ℤ)`, a group isomorphic to the
symmetric group `S_3`, to `PSL_2(ℤ)`. Stated here: there is no injective group homomorphism
from `S_3` (the permutations of `Fin 3`) to `PSL_2(ℤ) = SL_2(ℤ) / {±1}`. So the claimed
splitting does not exist. The reduction map itself is not formalized; the statement is the
stronger fact that `S_3` does not embed in `PSL_2(ℤ)` at all.

Not stated here: the question itself (an algorithm for presentations of `N`) and the claims
about `Sp_4(ℤ)` and higher rank groups.
-/

namespace OMA.S_mo_20814

/-- `S_3` does not embed in `PSL_2(ℤ)`. -/
theorem main :
    ∀ f : Equiv.Perm (Fin 3) →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ,
      ¬ Function.Injective f := by
  sorry

end OMA.S_mo_20814
