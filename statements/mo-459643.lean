import Mathlib

/-!
# Liouville numbers are transcendental

The question asks whether `e^ξ` is a Liouville number for every Liouville number `ξ`, starting from
the fact that every Liouville number is transcendental (a U-number). Formalized here: that fact:
every Liouville number `x` is transcendental over `ℤ`.

Source: https://mathoverflow.net/questions/459643
-/

namespace OMA.S_mo_459643

theorem main : ∀ x : ℝ, Liouville x → Transcendental ℤ x := by
  sorry

end OMA.S_mo_459643
