import OMAStatements.S_oeis_a051250

namespace OMA.R_oeis_a051250_R1

open OMA.S_oeis_a051250

/-- The proposed largest value 60 is itself a term of A051250. -/
def H1 : Prop := 60 ∈ {n : ℕ | IsTerm n}

/-- Every term of A051250 is at most 60. -/
def H2 : Prop := ∀ n ∈ {n : ℕ | IsTerm n}, n ≤ 60

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a051250.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a051250_R1
