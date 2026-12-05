import Mathlib

namespace OMA.S_oeis_a064496

def indexSet (p : ℕ) : Set ℕ := {k | 0 < k ∧ (k * p + 1) % 12 = 0}

def hasExpansion (p : ℕ) : Prop :=
  ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
    (4 : ℚ) / p = 1 / a + 1 / b + 1 / c

/-- The initial example and the Erdős–Straus cases with least multiplier seven. -/
theorem main : IsLeast (indexSet 17) 7 ∧ 4 * (30 : ℕ) = 17 * 7 + 1 ∧
    (∀ p : ℕ, p.Prime → p % 8 = 1 → IsLeast (indexSet p) 7 → hasExpansion p) := by
  sorry

end OMA.S_oeis_a064496
