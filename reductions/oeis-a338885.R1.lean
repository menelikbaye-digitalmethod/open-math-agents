import OMAStatements.S_oeis_a338885

namespace OMA.R_oeis_a338885_R1

open OMA.S_oeis_a338885

/-- The least entry in row `n`. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → IsLeast (row n) (b n)

/-- The greatest entry in row `n`. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → IsGreatest (row n) (n ^ 2 / 4 + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338885.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_oeis_a338885_R1
