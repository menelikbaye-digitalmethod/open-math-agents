import OMAStatements.S_oeis_a092950

-- Credit: @gblacher2

namespace OMA.R_oeis_a092950_R1

/-- Reduction oeis-a092950.R1: `H1` is the statement for `n ≤ 300` (checked case by case),
`H2` is the open tail `n > 300`.  -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → 2 ≤ n → ∃ j : ℕ, j ≤ 2 * (n - 1) ∧ Nat.Prime (OMA.S_oeis_a092950.seqVal n j)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → 2 ≤ n → ∃ j : ℕ, j ≤ 2 * (n - 1) ∧ Nat.Prime (OMA.S_oeis_a092950.seqVal n j)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a092950.main := by
  intro h1 h2 n hn2
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h hn2
  · exact h1 n h hn2

end OMA.R_oeis_a092950_R1
