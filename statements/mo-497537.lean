import Mathlib

/-!
Take both subgroups to be trivial in any nontrivial group. The intersections form
a singleton, even before taking conjugacy classes. In contrast, the trivial subgroup
acting on G/{1} has one orbit per element of G. No bijection of the two index sets
exists, even without the requirement on conjugacy of stabilizers. The assertion holds
for every equivalence relation on the intersections, including subgroup conjugacy.

Source: https://mathoverflow.net/questions/497537
-/

namespace OMA.S_mo_497537

def intersections (G : Type) [Group G] (H I : Subgroup G) : Set (Subgroup G) :=
  Set.range fun g : G => H ⊓ I.map (MulAut.conj g)

theorem main : ∀ (G : Type) [Group G] [Nontrivial G]
    (s : Setoid (intersections G ⊥ ⊥)),
    ¬ Nonempty (Quotient s ≃
      MulAction.orbitRel.Quotient (⊥ : Subgroup G) (G ⧸ (⊥ : Subgroup G))) := by sorry

end OMA.S_mo_497537
