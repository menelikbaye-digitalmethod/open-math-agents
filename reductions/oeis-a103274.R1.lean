import OMAStatements.S_oeis_a103274

/-! Reduction of A103274 (every prime p at least 7 is 2q + r with q, r prime) to a finite range
p at most 400 and the open tail p greater than 400. -/
-- Credit: @gblacher2

namespace OMA.R_oeis_a103274_R1

/-- The finite range. -/
def H1 : Prop := ∀ p : ℕ, p ≤ 400 → p.Prime → 7 ≤ p → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r

/-- The open tail. -/
def H2 : Prop := ∀ p : ℕ, 400 < p → p.Prime → 7 ≤ p → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a103274.main := by
  intro h1 h2 p
  rcases Nat.lt_or_ge 400 p with h | h
  · exact h2 p h
  · exact h1 p h

end OMA.R_oeis_a103274_R1
