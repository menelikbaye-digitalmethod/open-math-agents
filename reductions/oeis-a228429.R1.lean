import OMAStatements.S_oeis_a228429

-- Reduction oeis-a228429.R1: finite range up to 300 plus open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a228429_R1

open OMA.S_oeis_a228429

/-- Finite range (1 < n <= 300). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 300 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (p 39 x + p 40 y).Prime

/-- Open tail (beyond 300). -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (p 39 x + p 40 y).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a228429.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a228429_R1
