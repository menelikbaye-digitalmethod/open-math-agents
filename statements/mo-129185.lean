import Mathlib

/-!
# nilpotent fixed-point-free groups of automorphisms

Source: https://mathoverflow.net/questions/129185
Credit: @max-otc

Let G be a finite group and H a nilpotent subgroup of Aut(G). If C_G(H) = 1,
is G solvable?

Conventions: the question is stated in the affirmative. `Aut(G)` is `MulAut G`.
The condition `C_G(H) = 1` says that the only element of `G` fixed by every
automorphism in `H` is the identity. Solvability is `IsSolvable`.
-/

namespace OMA.S_mo_129185

theorem main : ∀ (G : Type*) [Group G] [Finite G] (H : Subgroup (MulAut G)),
    Group.IsNilpotent H →
    (∀ g : G, (∀ φ ∈ H, φ g = g) → g = 1) →
    IsSolvable G := by
  sorry

end OMA.S_mo_129185
