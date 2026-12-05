import OMAStatements.S_oeis_a094960

-- Reduction oeis-a094960.R1: finite range up to 500 plus open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a094960_R1

/-- Finite range (78 < k <= 500). -/
def H1 : Prop :=
  ∀ k : ℕ, 78 < k → k ≤ 500 → ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ≤ k % p + (k / p) % p

/-- Open tail (beyond 500). -/
def H2 : Prop :=
  ∀ k : ℕ, 500 < k → ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ≤ k % p + (k / p) % p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a094960.main := by
  intro h1 h2 k hk
  rcases Nat.lt_or_ge 500 k with h | h
  · exact h2 k h
  · exact h1 k hk h

end OMA.R_oeis_a094960_R1
