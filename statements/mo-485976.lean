import Mathlib

/-!
The question asks about the reduced trace of semisimple group algebras. This file states the
classical theorem that makes such group algebras semisimple, Maschke's theorem: for a finite group G
and a field k whose characteristic does not divide |G|, the group algebra k[G] is a semisimple ring.

Source: https://mathoverflow.net/questions/485976
-/

namespace OMA.S_mo_485976

/-- Maschke's theorem. -/
theorem main : ∀ (k G : Type) [Field k] [Group G] [Finite G], (Nat.card G : k) ≠ 0 →
    IsSemisimpleRing (MonoidAlgebra k G) := by
  sorry

end OMA.S_mo_485976
