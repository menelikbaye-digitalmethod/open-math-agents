import Mathlib

/-!
# Groups with trivial outer automorphism group and prescribed center

Source: https://mathoverflow.net/questions/373000
Credit: @petepp2

Given an arbitrary abelian group `A`, is there a group `G` with `Out(G) = 1` (every automorphism
is inner) and `Z(G) ≅ A`? Equivalently, for which `A` is `BA` the space of self-homotopy
equivalences of some `BG`? We state the positive answer for every abelian group.
-/

namespace OMA.S_mo_373000

/-- MathOverflow 373000: every abelian group is the center of a group without outer
automorphisms. -/
theorem main : ∀ (A : Type) [CommGroup A], ∃ (G : Type) (_ : Group G),
    (∀ φ : G ≃* G, ∃ g : G, ∀ x : G, φ x = g * x * g⁻¹) ∧
    Nonempty (Subgroup.center G ≃* A) := by
  sorry

end OMA.S_mo_373000
