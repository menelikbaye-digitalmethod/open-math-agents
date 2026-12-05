import Mathlib

namespace OMA.S_mo_440002

/-- In the extension `1 → C₃ → S₃ → C₂ → 1`, a transposition conjugates a
3-cycle to its distinct inverse. This is a concrete nontrivial monodromy
mechanism relevant to MathOverflow 440002. The subgroup exact sequence and
classifying-space fibration are not formalized.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main :
    let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    let t : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    a^3 = 1 ∧ t^2 = 1 ∧ t*a*t⁻¹ = a⁻¹ ∧ a ≠ a⁻¹ := by
  sorry

end OMA.S_mo_440002