import OMAStatements.S_oeis_a250204

-- Reduction oeis-a250204.R1: finite range up to 116 plus open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a250204_R1

/-- Finite range (n ≤ 116). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n < 174308 → n % 5 ≠ 4 → n ≤ 116 → ∃ k : ℕ, 0 < k ∧ (n * 6 ^ k + 1).Prime

/-- Open tail (beyond 116). -/
def H2 : Prop :=
  ∀ n : ℕ, 116 < n → 1 ≤ n → n < 174308 → n % 5 ≠ 4 → ∃ k : ℕ, 0 < k ∧ (n * 6 ^ k + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a250204.main := by
  intro h1 h2 n hp0 hp1 hp2
  rcases Nat.lt_or_ge 116 n with h | h
  · exact h2 n h hp0 hp1 hp2
  · exact h1 n hp0 hp1 hp2 h

end OMA.R_oeis_a250204_R1
