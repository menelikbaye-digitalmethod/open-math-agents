import Mathlib

/-!
# The Schröder-Bernstein theorem for sets

The question asks whether two injective Banach spaces that embed isometrically into each other must be
isometric, an isometric Schröder-Bernstein property; the poster's edit reports that the answer is no.
Formalized here: the theorem for sets that the question asks to upgrade: injections both ways give a
bijection.

Source: https://mathoverflow.net/questions/474509
-/

namespace OMA.S_mo_474509

theorem main : ∀ (α β : Type) (f : α → β) (g : β → α), Function.Injective f → Function.Injective g →
    ∃ h : α → β, Function.Bijective h := by
  sorry

end OMA.S_mo_474509
