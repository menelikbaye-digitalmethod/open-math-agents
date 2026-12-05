import OMAStatements.S_oeis_a303393

/-!
Reduction oeis-a303393.R1: splits the sum-of-two-T-terms conjecture at n = 300.
-/

-- Credit: @gblacher2

namespace OMA.R_oeis_a303393_R1

open OMA.S_oeis_a303393

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → 1 < n → ∃ a b : ℕ, T a ∧ T b ∧ n = a + b

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → 1 < n → ∃ a b : ℕ, T a ∧ T b ∧ n = a + b

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a303393.main := by
  intro h1 h2 n h1n
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h h1n
  · exact h1 n h h1n

end OMA.R_oeis_a303393_R1
