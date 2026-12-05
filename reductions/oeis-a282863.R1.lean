import OMAStatements.S_oeis_a282863

-- Reduction oeis-a282863.R1 of A282863: four-square cubic even-square conjecture split at n = 300.
-- Credit: @gblacher2

namespace OMA.R_oeis_a282863_R1

/-- Finite range: every natural number n <= 300 satisfies A282863. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
    ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2

/-- Open tail: every natural number n > 300 satisfies A282863. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
    ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282863.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a282863_R1
