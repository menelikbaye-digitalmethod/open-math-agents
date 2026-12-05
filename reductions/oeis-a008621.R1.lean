import OMAStatements.S_oeis_a008621

-- Reduction oeis-a008621.R1: split into the finite range n ≤ 300 and the open tail n > 300.
-- Credit: @gblacher2

namespace OMA.R_oeis_a008621_R1

/-- Finite range: n ≤ 300. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → 1 < n → (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1))

/-- Open tail: n > 300. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → 1 < n → (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a008621.main := by
  intro h1 h2 n hh0
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h hh0
  · exact h1 n h hh0

end OMA.R_oeis_a008621_R1
