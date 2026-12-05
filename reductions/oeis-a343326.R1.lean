import OMAStatements.S_oeis_a343326

/-! Reduction of A343326 (every n is (3 (a^3 + b^3) + c^3 + d^3) / 6 with a at least max b 1 and c at least max d 1) to the finite range n at most 400 and the open tail n greater than 400. -/
-- Credit: @gblacher2

namespace OMA.R_oeis_a343326_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 400 → ∃ a b c d : ℕ, max b 1 ≤ a ∧ max d 1 ≤ c ∧ (3 * (a ^ 3 + b ^ 3) + (c ^ 3 + d ^ 3)) / 6 = n

/-- The open tail. -/
def H2 : Prop := ∀ n : ℕ, 400 < n → ∃ a b c d : ℕ, max b 1 ≤ a ∧ max d 1 ≤ c ∧ (3 * (a ^ 3 + b ^ 3) + (c ^ 3 + d ^ 3)) / 6 = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a343326.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 400 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a343326_R1
