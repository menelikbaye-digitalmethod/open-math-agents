import OMAStatements.S_oeis_a250404

namespace OMA.R_oeis_a250404_R1

open OMA.S_oeis_a250404

/-- The proposed greatest value satisfies the totient-divisor property. -/
def H1 : Prop := 4294967295 ∈ {k : ℕ | IsTerm k}

/-- Every positive integer with the totient-divisor property is at most `4294967295`. -/
def H2 : Prop := ∀ k ∈ {k : ℕ | IsTerm k}, k ≤ 4294967295

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a250404.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a250404_R1
