import OMAStatements.S_oeis_a123487

/-! Reduction of A123487 (for every prime p there is a prime q with (q^p - 1)/(q - 1) prime) to the finite range p at most 53 and the open tail p greater than 53. -/
-- Credit: @gblacher2

namespace OMA.R_oeis_a123487_R1

/-- The finite range of primes p at most 53. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p ≤ 53 → ∃ q : ℕ, q.Prime ∧ ((q ^ p - 1) / (q - 1)).Prime

/-- The open tail of primes p greater than 53. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 53 < p → ∃ q : ℕ, q.Prime ∧ ((q ^ p - 1) / (q - 1)).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a123487.main := by
  intro h1 h2 p hp
  rcases Nat.lt_or_ge 53 p with h | h
  · exact h2 p hp h
  · exact h1 p hp h

end OMA.R_oeis_a123487_R1
