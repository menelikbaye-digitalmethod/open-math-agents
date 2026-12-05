import OMAStatements.S_oeis_a306592

-- Credit: @gblacher2

namespace OMA.R_oeis_a306592_R1

/-- Reduction oeis-a306592.R1: `H1` is the statement for `n ≤ 300` (checked case by case),
`H2` is the open tail `n > 300`.  -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → ∃ u v x y z : ℕ, OMA.S_oeis_a306592.IsGenPentagonal u ∧ OMA.S_oeis_a306592.IsGenPentagonal v ∧ OMA.S_oeis_a306592.IsGenPentagonal x ∧ OMA.S_oeis_a306592.IsGenPentagonal y ∧ OMA.S_oeis_a306592.IsGenPentagonal z ∧ u ^ 2 + 2 * v ^ 2 + 3 * x ^ 2 + 4 * y ^ 2 + 5 * z ^ 2 = n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ∃ u v x y z : ℕ, OMA.S_oeis_a306592.IsGenPentagonal u ∧ OMA.S_oeis_a306592.IsGenPentagonal v ∧ OMA.S_oeis_a306592.IsGenPentagonal x ∧ OMA.S_oeis_a306592.IsGenPentagonal y ∧ OMA.S_oeis_a306592.IsGenPentagonal z ∧ u ^ 2 + 2 * v ^ 2 + 3 * x ^ 2 + 4 * y ^ 2 + 5 * z ^ 2 = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306592.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h 
  · exact h1 n h 

end OMA.R_oeis_a306592_R1
