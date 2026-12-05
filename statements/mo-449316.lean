import Mathlib

namespace OMA.S_mo_449316

/-- A map `f : G → G` is right `H`-equivariant if
`f (g * h) = f g * h` for every `g : G` and every `h ∈ H`. -/
def RightEquivariant {G : Type*} [Group G] (H : Subgroup G) (f : G → G) : Prop :=
  ∀ g h : G, h ∈ H → f (g * h) = f g * h

/-- Classification of right `H`-equivariant self-maps of a group: such a map is
exactly `g ↦ F g * g` for a right `H`-invariant map `F`. -/
theorem main :
    ∀ {G : Type*} [Group G] (H : Subgroup G) (f : G → G),
      RightEquivariant H f ↔
        ∃ F : G → G,
          (∀ g h : G, h ∈ H → F (g * h) = F g) ∧
          ∀ g : G, f g = F g * g := by
  sorry

end OMA.S_mo_449316
