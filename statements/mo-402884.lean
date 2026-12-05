import Mathlib

/-!
# A finitely presented group isomorphic to its own square

Source: https://mathoverflow.net/questions/402884
Credit: @petepp2

Does there exist a nontrivial finitely presented group `G` such that `G ≅ G × G`? (Finitely
generated examples are known, but they are not finitely presented.)

We state the positive answer.
-/

namespace OMA.S_mo_402884

/-- MathOverflow 402884: some nontrivial finitely presented group is isomorphic to its square. -/
theorem main : ∃ (G : Type) (_ : Group G),
    Group.IsFinitelyPresented G ∧ Nontrivial G ∧ Nonempty (G ≃* G × G) := by
  sorry

end OMA.S_mo_402884
