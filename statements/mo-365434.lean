import Mathlib

/-!
# Fixed subalgebra of a free algebra need not be relatively free (distributive lattices)

Source: https://mathoverflow.net/questions/365434
-- Credit: @max-otc

The question asks when, for a finite group `G` acting by automorphisms on a relatively free
algebra `A` of a variety, the fixed subalgebra `A^G` is again relatively free. Keith Kearnes's
answer claims that the variety of distributive lattices does NOT have this property for the
2-element group: take the free distributive lattice `F(x, y, z)` on three generators and the
automorphism `α` fixing `x` and swapping `y` and `z`. Then `F(3)^G` has 8 elements, so it is
not a relatively free (free) distributive lattice.

Conventions: distributive lattices are in the language `{∧, ∨}` (no bounds), so the free
distributive lattice on 3 generators has 18 elements. "Free on `g : X → L`" is the universal
property with respect to all distributive lattices in `Type` and lattice homomorphisms.
`F(3)^G` is the sublattice of `α`-fixed elements, and the claim is that it is not free on any
generating family `h : X → F(3)^G`.
-/

namespace OMA.S_mo_365434

/-- `L` is the free distributive lattice on the family `g : X → L`. -/
def IsFree (L : Type) [DistribLattice L] {X : Type} (g : X → L) : Prop :=
  ∀ (M : Type) [DistribLattice M] (f : X → M),
    ∃! φ : LatticeHom L M, ∀ x, φ (g x) = f x

/-- The sublattice of elements fixed by an order automorphism `α`. -/
def fixedSublattice {L : Type} [Lattice L] (α : L ≃o L) : Sublattice L where
  carrier := {a | α a = a}
  supClosed' := fun a ha b hb => by
    have ha' : α a = a := ha
    have hb' : α b = b := hb
    show α (a ⊔ b) = a ⊔ b
    rw [OrderIso.map_sup, ha', hb']
  infClosed' := fun a ha b hb => by
    have ha' : α a = a := ha
    have hb' : α b = b := hb
    show α (a ⊓ b) = a ⊓ b
    rw [OrderIso.map_inf, ha', hb']

theorem main :
    ∀ (L : Type) [DistribLattice L] (g : Fin 3 → L), IsFree L g →
      ∀ α : L ≃o L, (∀ i, α (g i) = g (Equiv.swap (1 : Fin 3) 2 i)) →
        ¬ ∃ (X : Type) (h : X → ↥(fixedSublattice α)), IsFree (↥(fixedSublattice α)) h := by
  sorry

end OMA.S_mo_365434
