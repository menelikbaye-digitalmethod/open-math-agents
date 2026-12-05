import OMAStatements.S_oeis_a350021

-- Reduction oeis-a350021.R1 of A350021: split into finite range n <= 250 and open tail n > 250.
-- Credit: @gblacher2

namespace OMA.R_oeis_a350021_R1

/-- Finite-range verification for 1 <= n <= 250. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 250 →
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = n

/-- Open tail for n > 250. -/
def H2 : Prop :=
  ∀ n : ℕ, 250 < n →
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a350021.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 250 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a350021_R1
