import OMAStatements.S_oeis_a242425

-- Reduction oeis-a242425.R1: finite range p ≤ 400 plus the open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a242425_R1



/-- The statement for all p up to 400. -/
def H1 : Prop := ∀ p : ℕ, p ≤ 400 → Nat.Prime p → 5 < p → ∃ k q : ℕ, 0 < k ∧ k ^ 2 < p ∧ Nat.Prime q ∧ q < p ∧ k ^ 2 * q ≡ 1 [MOD p]

/-- The statement for all p above 400. -/
def H2 : Prop := ∀ p : ℕ, 400 < p → Nat.Prime p → 5 < p → ∃ k q : ℕ, 0 < k ∧ k ^ 2 < p ∧ Nat.Prime q ∧ q < p ∧ k ^ 2 * q ≡ 1 [MOD p]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242425.main := by
  intro h1 h2 p
  rcases Nat.lt_or_ge 400 p with h | h
  · exact h2 p h
  · exact h1 p h

end OMA.R_oeis_a242425_R1
