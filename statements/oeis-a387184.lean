import Mathlib

namespace OMA.S_oeis_a387184

def contains (d : ℕ) : Prop :=
  ∃ a b c z : ℕ, 0 < a ∧ a < b ∧ b < c ∧ c < d ∧
    a.factorial * b.factorial * c.factorial * d.factorial = z ^ 2

theorem main : (∀ n m : ℕ, 1 < n → 1 < m → contains (n ^ 2 * m)) ∧
    (∀ p : ℕ, Nat.Prime p → Odd p → contains (p ^ 2)) ∧
    (∀ d : ℕ, 0 < d → ¬ Squarefree d → d ≠ 4 → contains d) ∧ ¬ contains 4 := by
  sorry

end OMA.S_oeis_a387184
