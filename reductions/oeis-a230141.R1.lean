import OMAStatements.S_oeis_a230141

-- Reduction oeis-a230141.R1: finite range up to 200 plus open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a230141_R1

open OMA.S_oeis_a230141

/-- Finite range (2 < n <= 200). -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 200 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ y ≤ z ∧ x + y + z = n ∧ InA230138 (6 * x - 1) ∧ InA230138 (6 * y - 1) ∧ InA230138 (6 * z - 1) ∧ (6 * (y + z) + 1).Prime

/-- Open tail (beyond 200). -/
def H2 : Prop :=
  ∀ n : ℕ, 200 < n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ y ≤ z ∧ x + y + z = n ∧ InA230138 (6 * x - 1) ∧ InA230138 (6 * y - 1) ∧ InA230138 (6 * z - 1) ∧ (6 * (y + z) + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a230141.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 200 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a230141_R1
