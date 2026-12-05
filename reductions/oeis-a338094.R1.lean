import OMAStatements.S_oeis_a338094

-- Reduction oeis-a338094.R1 of A338094: four-square power-of-two conjecture split at n = 300.
-- Credit: @gblacher2

namespace OMA.R_oeis_a338094_R1

/-- Finite range: 0 < n <= 300 satisfies A338094. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 → ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
    2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2

/-- Open tail: n > 300 satisfies A338094. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
    2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338094.main := by
  intro h1 h2 n hpos
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h
  · exact h1 n hpos h

end OMA.R_oeis_a338094_R1
