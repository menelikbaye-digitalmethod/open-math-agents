import Mathlib

/-!
# The Schröder-Bernstein theorem

The question asks about the failure of the Cantor-Bernstein property in a forcing extension by the Levy
collapse. Formalized here: the theorem whose failure is studied: injections both ways between two sets
give a bijection.

Source: https://mathoverflow.net/questions/159481
-/

namespace OMA.S_mo_159481

theorem main : ∀ (α β : Type) (f : α → β) (g : β → α), Function.Injective f → Function.Injective g →
    ∃ h : α → β, Function.Bijective h := by
  sorry

end OMA.S_mo_159481
