import OMAStatements.S_oeis_a398183

/-! Reduction of A398183 (for n at least 3, 2n has fewer than two unordered Goldbach partitions iff n is 3, 4 or 6) to the finite range n at most 200 and the open tail n greater than 200. -/
-- Credit: @gblacher2

open OMA.S_oeis_a398183

namespace OMA.R_oeis_a398183_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 200 → 3 ≤ n →
    ((¬ ∃ p q : ℕ, p < q ∧ hasGoldbachPartner n p ∧ hasGoldbachPartner n q) ↔
      n = 3 ∨ n = 4 ∨ n = 6)

/-- The open tail. -/
def H2 : Prop := ∀ n : ℕ, 200 < n → 3 ≤ n →
    ((¬ ∃ p q : ℕ, p < q ∧ hasGoldbachPartner n p ∧ hasGoldbachPartner n q) ↔
      n = 3 ∨ n = 4 ∨ n = 6)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a398183.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 200 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a398183_R1
