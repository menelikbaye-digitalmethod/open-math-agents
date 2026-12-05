import Mathlib.Order.Hom.Lattice
import Mathlib.Order.CompleteLattice.Basic

/-!
# Simultaneous extension of two interval isomorphisms

Source: https://mathoverflow.net/questions/474771
Credit: @tewald2024

The question asks for a characterization. The criterion uses only the order
on the elements incomparable with the cut and their meets and joins with it.
In a bounded lattice the lower and upper principal sets are the two closed
intervals in the question. An order isomorphism of lattices is a lattice
isomorphism. The hypothesis records the requested nondistributive case.
-/

namespace OMA.S_mo_474771

abbrev Below {L : Type*} [LE L] (x : L) := {z : L // z ≤ x}
abbrev Above {L : Type*} [LE L] (x : L) := {z : L // x ≤ z}
abbrev Across {L : Type*} [LE L] (x : L) := {z : L // ¬z ≤ x ∧ ¬x ≤ z}

def lowLabel {L : Type*} [Lattice L] (x : L) (z : Across x) : Below x :=
  ⟨z.1 ⊓ x, inf_le_right⟩

def highLabel {L : Type*} [Lattice L] (x : L) (z : Across x) : Above x :=
  ⟨z.1 ⊔ x, le_sup_right⟩

def ExtensionSymmetric (L : Type*) [Lattice L] : Prop :=
  ∀ (x y : L) (f : Below x ≃o Below y) (g : Above x ≃o Above y),
    ∃ h : L ≃o L, (∀ a : Below x, h a.1 = (f a).1) ∧
      (∀ b : Above x, h b.1 = (g b).1)

def ProfileCriterion (L : Type*) [Lattice L] : Prop :=
  ∀ (x y : L) (f : Below x ≃o Below y) (g : Above x ≃o Above y),
    ∃ h : Across x ≃o Across y, ∀ z : Across x,
      f (lowLabel x z) = lowLabel y (h z) ∧ g (highLabel x z) = highLabel y (h z)

theorem main : ∀ (L : Type*) [CompleteLattice L],
    (∃ a b c : L, a ⊓ (b ⊔ c) ≠ (a ⊓ b) ⊔ (a ⊓ c)) →
    (ExtensionSymmetric L ↔ ProfileCriterion L) := by
  sorry

end OMA.S_mo_474771
