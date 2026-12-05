import OMAStatements.S_oeis_a306225

-- Credit: @gblacher2

namespace OMA.R_oeis_a306225_R1

/-- Reduction oeis-a306225.R1: `H1` is the statement for `n ≤ 300` (checked case by case),
`H2` is the open tail `n > 300`.  -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → 0 < n → ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ OMA.S_oeis_a306225.pen y < OMA.S_oeis_a306225.pen z ∧ (n : ℤ) = w + x ^ 5 + OMA.S_oeis_a306225.pen y + OMA.S_oeis_a306225.pen z

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → 0 < n → ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ OMA.S_oeis_a306225.pen y < OMA.S_oeis_a306225.pen z ∧ (n : ℤ) = w + x ^ 5 + OMA.S_oeis_a306225.pen y + OMA.S_oeis_a306225.pen z

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306225.main := by
  intro h1 h2 n hn0
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h hn0
  · exact h1 n h hn0

end OMA.R_oeis_a306225_R1
