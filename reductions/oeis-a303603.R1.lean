import OMAStatements.S_oeis_a303603

-- Reduction oeis-a303603.R1 of A303603: split into the finite range n ≤ 300 and the open tail n > 300.
-- Credit: @gblacher2

namespace OMA.R_oeis_a303603_R1

/-- Finite range: 4 ≤ n ≤ 300. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → 4 ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 2 * n

/-- Open tail: n > 300. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → 4 ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 2 * n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a303603.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h hn
  · exact h1 n h hn

end OMA.R_oeis_a303603_R1
