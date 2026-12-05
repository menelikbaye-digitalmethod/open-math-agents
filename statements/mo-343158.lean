import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.Subgroup.Center

/-!
# Writing canonically a transitive action as quotient of a simply transitive action

Source: https://mathoverflow.net/questions/343158 (2019).
Credit: @yhay81

The question asks for a canonical (functorial) way to write a transitive action of a finite
group `G` on `Y` as a quotient of a regular action of a group `Ĝ` mapping onto `G`. In a comment
Yves Cornulier explains that a functorial construction would make the automorphism group
`Aut_G(G/H)` of the action on `G/H` embed into `G`, and gives an example where it does not:
`G` the quaternion group and `H` its 2-element centre. There `Aut_G(G/H) ≅ N_G(H)/H = G/H`,
since the centre is normal.

Stated here: the group-theoretic fact behind that example. For the quaternion group `Q₈`
(`QuaternionGroup 2`, of order 8) and its centre `Z`, there is no injective group
homomorphism `Q₈ ⧸ Z →* Q₈`.

Not stated here: the identification `Aut_G(G/H) ≅ N_G(H)/H`, the deduction that no functorial
construction exists, and the question's own construction problem.
-/

namespace OMA.S_mo_343158

/-- The quotient of the quaternion group by its centre does not embed into the quaternion
group. -/
theorem main :
    ¬ ∃ f : QuaternionGroup 2 ⧸ Subgroup.center (QuaternionGroup 2) →* QuaternionGroup 2,
      Function.Injective f := by
  sorry

end OMA.S_mo_343158
