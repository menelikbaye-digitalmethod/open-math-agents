import OMAStatements.S_oeis_a301891

-- Reduction oeis-a301891.R1: finite range up to 200 plus open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a301891_R1

/-- Finite range (n ≤ 200). -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 200 → ∃ x y z w k : ℕ, 2 * n ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ x + 3 * y + 5 * z + 15 * w = 4 ^ k

/-- Open tail (beyond 200). -/
def H2 : Prop :=
  ∀ n : ℕ, 200 < n → 0 < n → ∃ x y z w k : ℕ, 2 * n ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ x + 3 * y + 5 * z + 15 * w = 4 ^ k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a301891.main := by
  intro h1 h2 n hp0
  rcases Nat.lt_or_ge 200 n with h | h
  · exact h2 n h hp0
  · exact h1 n hp0 h

end OMA.R_oeis_a301891_R1
