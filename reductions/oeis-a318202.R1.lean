import OMAStatements.S_oeis_a318202

/-! Reduction of A318202 (every prime p at least 11 is a sum of three twin primes) to the finite range p at most 400 and the open tail p greater than 400. -/
-- Credit: @gblacher2

namespace OMA.R_oeis_a318202_R1

open OMA.S_oeis_a318202

/-- The finite range. -/
def H1 : Prop := ∀ p : ℕ, p ≤ 400 → p.Prime → 11 ≤ p → ∃ a b c : ℕ, Twin a ∧ Twin b ∧ Twin c ∧ p = a + b + c

/-- The open tail. -/
def H2 : Prop := ∀ p : ℕ, 400 < p → p.Prime → 11 ≤ p → ∃ a b c : ℕ, Twin a ∧ Twin b ∧ Twin c ∧ p = a + b + c

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a318202.main := by
  intro h1 h2 p
  rcases Nat.lt_or_ge 400 p with h | h
  · exact h2 p h
  · exact h1 p h

end OMA.R_oeis_a318202_R1
