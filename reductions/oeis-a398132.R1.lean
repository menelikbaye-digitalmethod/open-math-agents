import OMAStatements.S_oeis_a398132

/-! Reduction of A398132 (every prime n greater than 3 is the mean of two primes p < n < q) to the finite range n at most 400 and the open tail n greater than 400. -/
-- Credit: @gblacher2

namespace OMA.R_oeis_a398132_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 400 → n.Prime → 3 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n

/-- The open tail. -/
def H2 : Prop := ∀ n : ℕ, 400 < n → n.Prime → 3 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a398132.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 400 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a398132_R1
