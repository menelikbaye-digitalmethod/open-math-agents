import Mathlib

/-!
# Alternating quotients of (2,3,7;10)

Source: https://mathoverflow.net/questions/198749
Credit: @brennanmceachran

The question concerns nonabelian simple alternating groups. By the universal
property of the presentation, a surjection onto such a group is equivalent to
a generating pair in it satisfying the four defining relations.
-/

namespace OMA.S_mo_198749

theorem main :
    ∃ n : ℕ, 5 ≤ n ∧ ∃ a b : alternatingGroup (Fin n),
      a ^ 2 = 1 ∧ b ^ 3 = 1 ∧ (a * b) ^ 7 = 1 ∧
      (a⁻¹ * b⁻¹ * a * b) ^ 10 = 1 ∧
      Subgroup.closure ({a, b} : Set (alternatingGroup (Fin n))) = ⊤ := by
  sorry

end OMA.S_mo_198749
