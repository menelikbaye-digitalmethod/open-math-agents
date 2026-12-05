import Mathlib

/-! Source: Andro Zimone, https://mathoverflow.net/questions/250775 (CC BY-SA).
Among semiprimitive commutative rings, the stated finite intersection property
characterizes the Artinian rings. A finset infimum includes the empty case. -/

namespace OMA.S_mo_250775

theorem main : ∀ (R : Type) [CommRing R], Ring.jacobson R = ⊥ →
    ((∀ (ι : Type) (I : ι → Ideal R), (∀ i, (I i).FG) → iInf I = ⊥ →
      ∃ s : Finset ι, s.inf I = ⊥) ↔ IsArtinianRing R) := by sorry

end OMA.S_mo_250775
