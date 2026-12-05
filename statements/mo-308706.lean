import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Perm.Basic

/-!
# The nilpotentizer of the Hirsch-Plotkin radical in a finitely generated poly-(locally nilpotent) group

Source: https://mathoverflow.net/questions/308706
Credit: @yhay81

For an element `x` of a group `G` the source defines the nilpotentizer
`Nil_G(x) = {g ∈ G | ⟨x, g⟩ is nilpotent}` and remarks: "Such set is not in general a subgroup
as one can see, for example, by looking at the nilpotentizer of `(12)(34)` inside `S₄`." That
example is stated here: in `S₄` (permutations of `Fin 4 = {0, 1, 2, 3}`, so `(12)(34)` becomes
`(0 1)(2 3)`), the nilpotentizer of `(0 1)(2 3)` is not the carrier of any subgroup.

Not stated here: the source's general remarks on nilpotentizers and its actual question about
the nilpotentizer of the Hirsch–Plotkin radical in finitely generated poly-(locally nilpotent)
groups.
-/

namespace OMA.S_mo_308706

/-- The nilpotentizer `Nil_G(x) = {g ∈ G | ⟨x, g⟩ is nilpotent}`. -/
def nilpotentizer {G : Type} [Group G] (x : G) : Set G :=
  {g | Group.IsNilpotent (Subgroup.closure ({x, g} : Set G))}

/-- The nilpotentizer of `(0 1)(2 3)` in `S₄` is not a subgroup. -/
theorem main :
    ¬ ∃ H : Subgroup (Equiv.Perm (Fin 4)),
      (H : Set (Equiv.Perm (Fin 4))) = nilpotentizer (Equiv.swap 0 1 * Equiv.swap 2 3) := by
  sorry

end OMA.S_mo_308706
