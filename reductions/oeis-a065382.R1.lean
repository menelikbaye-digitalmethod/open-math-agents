import OMAStatements.S_oeis_a065382

-- Reduction oeis-a065382.R1 of A065382: split into finite range n <= 250 and open tail n > 250.
-- Credit: @gblacher2

namespace OMA.R_oeis_a065382_R1

/-- Finite-range verification for 1 <= n <= 250. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 250 →
    ∃ p : ℕ, Nat.Prime p ∧ n * (n + 1) / 2 < p ∧ p ≤ (n + 1) * (n + 2) / 2

/-- Open tail for n > 250. -/
def H2 : Prop :=
  ∀ n : ℕ, 250 < n →
    ∃ p : ℕ, Nat.Prime p ∧ n * (n + 1) / 2 < p ∧ p ≤ (n + 1) * (n + 2) / 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a065382.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 250 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a065382_R1
