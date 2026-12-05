import OMAStatements.S_oeis_a243374

-- Reduction oeis-a243374.R1: finite range n ≤ 200 plus the open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a243374_R1

open OMA.S_oeis_a243374

/-- The statement for all n up to 200. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 200 → 0 < n → (n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) → ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime

/-- The statement for all n above 200. -/
def H2 : Prop := ∀ n : ℕ, 200 < n → 0 < n → (n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) → ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a243374.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 200 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a243374_R1
