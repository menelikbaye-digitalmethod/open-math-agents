import Mathlib

/-!
# Identities of the commutator operation

With `[x,y] = x⁻¹ y⁻¹ x y`, the question lists identities in the binary operation `[.,.]`
that hold in every group: `[x,x] = 1`, `[[x,y],[y,x]] = 1`, and the three-variable identity
`[[[x,y],z],[z,[y,x]]] = [[[x,y],z],[[x,y],[z,[y,x]]]]` ("one can check").

This file formalizes exactly these three listed identities, for an arbitrary group `G`
(in the first universe). The open part of the question (whether all identities follow from
them) is not formalized.

Source: https://mathoverflow.net/questions/233393
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_233393

/-- The commutator `[x,y] = x⁻¹ y⁻¹ x y`. -/
def comm {G : Type} [Group G] (x y : G) : G := x⁻¹ * y⁻¹ * x * y

theorem main : ∀ (G : Type) [Group G] (x y z : G),
    comm x x = 1 ∧ comm (comm x y) (comm y x) = 1 ∧
      comm (comm (comm x y) z) (comm z (comm y x)) =
        comm (comm (comm x y) z) (comm (comm x y) (comm z (comm y x))) := by sorry

end OMA.S_mo_233393
