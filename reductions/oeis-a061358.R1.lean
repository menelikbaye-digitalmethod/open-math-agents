import OMAStatements.S_oeis_a061358

-- Reduction oeis-a061358.R1: finite range up to 300 plus open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a061358_R1

open OMA.S_oeis_a061358

/-- Finite range (n ≤ 300). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 300 → 0 < a (2 * n)

/-- Open tail (beyond 300). -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → 1 < n → 0 < a (2 * n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a061358.main := by
  intro h1 h2 n hp0
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h hp0
  · exact h1 n hp0 h

end OMA.R_oeis_a061358_R1
