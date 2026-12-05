import Mathlib

/-!
# For what $C^*$ algebras $A$ do different types of projection equivalence agree?

Source: https://mathoverflow.net/questions/403540
Credit: @bry789123-star

The post recalls, as the one well-known result it has seen, that in a unital C*-algebra two
projections are unitarily equivalent iff they are Murray-von Neumann equivalent and their
complements are Murray-von Neumann equivalent. Standard definitions are used:
`p ~u q` means `u * p * u⋆ = q` for some unitary `u`, and `p ~mvn q` means `v⋆ * v = p` and
`v * v⋆ = q` for some `v`. The post's wider question (for which C*-algebras the various
equivalences coincide) is not what is stated here.
-/

namespace OMA.S_mo_403540

theorem main : ∀ (A : Type*) [CStarAlgebra A] (p q : A),
    IsStarProjection p → IsStarProjection q →
    ((∃ u ∈ unitary A, u * p * star u = q) ↔
      ((∃ v : A, star v * v = p ∧ v * star v = q) ∧
        (∃ w : A, star w * w = 1 - p ∧ w * star w = 1 - q))) := by
  sorry

end OMA.S_mo_403540
