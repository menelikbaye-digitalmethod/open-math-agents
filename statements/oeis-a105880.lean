import Mathlib

namespace OMA.S_oeis_a105880

def primitive (p : ℕ) (a : ZMod p) : Prop :=
  orderOf a = p - 1

/-- The membership characterization and residue classes in the entry. -/
theorem main : ∀ p : ℕ, p.Prime →
    (primitive p (-8) ↔ primitive p (-2) ∧ p % 3 ≠ 1) ∧
    (primitive p (-8) → p % 24 = 5 ∨ p % 24 = 23) := by
  sorry

end OMA.S_oeis_a105880
