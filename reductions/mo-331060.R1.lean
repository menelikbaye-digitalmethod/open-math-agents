import OMAStatements.S_mo_331060

namespace OMA.R_mo_331060_R1

open OMA.S_mo_331060

/-- There is a good set of cardinality `3`. -/
def H1 : Prop := 3 ∈ {n : ℕ | ∃ s : Finset ℕ, s.card = n ∧ Good s}

/-- Every good set has cardinality at most `3`. -/
def H2 : Prop := ∀ n ∈ {n : ℕ | ∃ s : Finset ℕ, s.card = n ∧ Good s}, n ≤ 3

theorem main : H1 → H2 → type_of% @OMA.S_mo_331060.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_331060_R1
