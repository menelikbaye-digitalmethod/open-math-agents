import Mathlib

/-!
# A four-factor universal identity for S₃

The question notes that S₃ provides a counterexample to the hypothesis that
the minimal number of conjugates equals the group exponent. Let r be the
transposition (1 2). For every x in S₃, the four conjugates x, x, r⁻¹xr,
r⁻¹xr have product 1. This verifies the displayed four-factor identity;
it does not assert that four is minimal.

Source: https://mathoverflow.net/questions/194855
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_194855

theorem main : let r : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    ∀ x : Equiv.Perm (Fin 3), x * x * (r⁻¹ * x * r) * (r⁻¹ * x * r) = 1 := by sorry

end OMA.S_mo_194855