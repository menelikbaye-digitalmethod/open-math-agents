import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Commutator

/-!
# Free generators for the fat commutator subgroup

Source: https://mathoverflow.net/questions/220169
Credit: @yhay81

In the free group `⟨x, y, z⟩` the question lets `X` be the smallest normal subgroup
containing `x`, "or equivalently the kernel of the map `⟨x, y, z⟩ → ⟨y, z⟩`" (the map killing
`x`), defines `Y`, `Z` in the same way, and `K = X ∩ Y ∩ Z`. With
`A = {[u, [v, w]] : (u, v, w) ∈ X × Y × Z}` it says that it is easy to see that `A ⊆ K`.

Stated here: these two side claims. The free group is `FreeGroup (Fin 3)` with
`x, y, z = of 0, of 1, of 2`, and the map killing the `i`-th generator is the endomorphism
sending `of i` to `1` and fixing the other two generators (its image is the subgroup
`⟨y, z⟩` for `i = 0`). (1) For each `i`, the normal closure of `of i` is the kernel of that
map. (2) For `u ∈ X`, `v ∈ Y`, `w ∈ Z`, the commutator `⁅u, ⁅v, w⁆⁆` lies in `X ⊓ Y ⊓ Z`.

Not stated here: the question itself, a free basis of the fat commutator subgroup `K`, and
whether `A` generates `K`.
-/

namespace OMA.S_mo_220169

open scoped commutatorElement

/-- The normal closure of the `i`-th generator (`X`, `Y`, `Z` for `i = 0, 1, 2`). -/
def N (i : Fin 3) : Subgroup (FreeGroup (Fin 3)) :=
  Subgroup.normalClosure {FreeGroup.of i}

/-- The homomorphism killing the `i`-th generator and fixing the other two. -/
def kill (i : Fin 3) : FreeGroup (Fin 3) →* FreeGroup (Fin 3) :=
  FreeGroup.lift fun j => if j = i then 1 else FreeGroup.of j

/-- `X` is the kernel of the map killing `x` (and likewise for `y`, `z`), and `A ⊆ K`. -/
theorem main :
    (∀ i : Fin 3, N i = (kill i).ker) ∧
      ∀ u ∈ N 0, ∀ v ∈ N 1, ∀ w ∈ N 2, ⁅u, ⁅v, w⁆⁆ ∈ N 0 ⊓ N 1 ⊓ N 2 := by
  sorry

end OMA.S_mo_220169
