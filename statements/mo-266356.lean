import Mathlib

namespace OMA.S_mo_266356

/-- Source: https://mathoverflow.net/questions/266356
An incidence-level consequence of a proper three-edge-coloring of a cubic
graph: the color-0 edges form a perfect matching, and their complement has
exactly two incident edges at each vertex. The result does not assert the
converse or formalize the cycle parity of the resulting 2-factor. -/
theorem main : ∀ (V E : Type) (incident : V → E → Prop) (color : E → Fin 3) (h : ∀ v c, ∃! e, incident v e ∧ color e = c),
    (∀ v, ∃! e, incident v e ∧ color e = 0) ∧
    (∀ v, ∃ e₁ e₂, e₁ ≠ e₂ ∧ incident v e₁ ∧ incident v e₂ ∧
      ∀ e, (incident v e ∧ color e ≠ 0) ↔ e = e₁ ∨ e = e₂) := by
  sorry

end OMA.S_mo_266356
