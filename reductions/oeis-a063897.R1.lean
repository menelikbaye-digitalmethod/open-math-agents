import OMAStatements.S_oeis_a063897

/-! Reduction of A063897 (for every n some k exceeds the Fermat numbers F_0, ..., F_n with every k - F_j prime) to the finite range n at most 4 and the open tail n greater than 4. -/
-- Credit: @gblacher2

open OMA.S_oeis_a063897

namespace OMA.R_oeis_a063897_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 4 → ∃ k : ℕ, ∀ j ≤ n, F j < k ∧ (k - F j).Prime

/-- The open tail. -/
def H2 : Prop := ∀ n : ℕ, 4 < n → ∃ k : ℕ, ∀ j ≤ n, F j < k ∧ (k - F j).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a063897.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 4 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a063897_R1
