import Mathlib

/-!
# Injections both ways give a bijection

The question compares the Weak Power Hypothesis with a version that uses injections instead of
bijections. Formalized here: the theorem that relates the two notions for sets themselves
(Schröder-Bernstein): injections `x → y` and `y → x` give a bijection `x → y`.

Source: https://mathoverflow.net/questions/436751
-/

namespace OMA.S_mo_436751

theorem main : ∀ (α β : Type) (f : α → β) (g : β → α), Function.Injective f → Function.Injective g →
    ∃ h : α → β, Function.Bijective h := by
  sorry

end OMA.S_mo_436751
