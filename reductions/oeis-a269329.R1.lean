import OMAStatements.S_oeis_a269329

-- Reduction oeis-a269329.R1: finite range plus open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a269329_R1

/-- The statement for `n ≤ 300` (finite range, checked case by case). -/
def H1 : Prop := ∀ n : ℕ, n ≤ 300 → 6 < n → (Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p + q) ∧ (Odd n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = 2 * p + q)

/-- The statement for `300 < n` (the open tail). -/
def H2 : Prop := ∀ n : ℕ, 300 < n → 6 < n → (Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p + q) ∧ (Odd n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = 2 * p + q)

/-- The two ranges together give the full statement. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a269329.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a269329_R1
