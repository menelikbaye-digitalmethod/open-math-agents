import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Centralizer of a cyclic subgroup within the group algebra ℂ S_N of the symmetric group

Source: https://mathoverflow.net/questions/348612
Credit: @yhay81

The question asks for the structure of the centralizer of the cyclic shift `σ = (1 2 … N)`
in the group algebra `ℂ S_N`. An answer first gave the dimension `(N - 1)! + 1`. A comment by
Mark Wildon on that answer corrects it for `N = 3`: the centralizer of `σ = (1, 2, 3)` in
`ℂ S_3` has the linear basis `id`, `(1, 2, 3)`, `(1, 3, 2)` and `(1, 2) + (2, 3) + (3, 1)`,
so its dimension is `4`, not `(3 - 1)! + 1 = 3`.

That claim is stated here. The points `1, 2, 3` are `0, 1, 2 : Fin 3`, so `σ` is
`finRotate 3` (`i ↦ i + 1` mod 3), `σ * σ = (1, 3, 2)`, and `e g` is the basis element of the
group algebra for the permutation `g`. The statement says that an element commutes with `e σ`
exactly when it lies in the span of the four listed elements, and that these four are linearly
independent.

Not stated here: general `N`, the structure of the centralizer as an algebra, and the
question's maximal commutative subalgebras.
-/

namespace OMA.S_mo_348612

/-- The 3-cycle `σ = (1, 2, 3)`, written on `Fin 3 = {0, 1, 2}`. -/
abbrev σ : Equiv.Perm (Fin 3) := finRotate 3

/-- The basis element of `ℂ S_3` for the permutation `g`. -/
noncomputable abbrev e (g : Equiv.Perm (Fin 3)) : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) :=
  MonoidAlgebra.single g 1

/-- The sum of the three transpositions `(1, 2) + (2, 3) + (3, 1)`. -/
noncomputable abbrev t : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) :=
  e (Equiv.swap 0 1) + e (Equiv.swap 1 2) + e (Equiv.swap 2 0)

/-- The centralizer of `σ` in `ℂ S_3` has the linear basis `id, σ, σ², t`. -/
theorem main :
    (∀ f : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)),
      e σ * f = f * e σ ↔ f ∈ Submodule.span ℂ {e 1, e σ, e (σ * σ), t}) ∧
    LinearIndependent ℂ ![e 1, e σ, e (σ * σ), t] := by
  sorry

end OMA.S_mo_348612
