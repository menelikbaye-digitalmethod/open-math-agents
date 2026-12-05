import OMAStatements.S_oeis_a349787

-- Reduction oeis-a349787.R1 of A349787: split into finite range n <= 250 and open tail n > 250.
-- Credit: @gblacher2

namespace OMA.R_oeis_a349787_R1

/-- Finite-range verification for 2 <= n <= 250. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 250 →
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ n = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b

/-- Open tail for n > 250. -/
def H2 : Prop :=
  ∀ n : ℕ, 250 < n →
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ n = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a349787.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 250 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a349787_R1
