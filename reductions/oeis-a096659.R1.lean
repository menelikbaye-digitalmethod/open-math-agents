import OMAStatements.S_oeis_a096659

/-! Reduction of A096659 (existence of C such that x^2 + (2n - 1)x + C is prime for all x at most n) to the finite range 1 at most n at most 20 (all known terms via Euler polynomial shift) and the open tail n greater than 20. -/
-- Credit: @gblacher2

namespace OMA.R_oeis_a096659_R1

/-- The finite range covering all known terms of A096659. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 20 → ∃ C : ℕ, ∀ x ≤ n, (x ^ 2 + (2 * n - 1) * x + C).Prime

/-- The open tail beyond the Euler polynomial range. -/
def H2 : Prop := ∀ n : ℕ, 20 < n → ∃ C : ℕ, ∀ x ≤ n, (x ^ 2 + (2 * n - 1) * x + C).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a096659.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 20 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a096659_R1
