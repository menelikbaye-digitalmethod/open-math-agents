import OMAStatements.S_oeis_a108068

namespace OMA.R_oeis_a108068_R1

open OMA.S_oeis_a108068

/-- The value 6 occurs in the sequence. -/
def H1 : Prop := 6 ∈ Set.range a

/-- Every value of the sequence is at most 6. -/
def H2 : Prop := ∀ x ∈ Set.range a, x ≤ 6

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a108068.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a108068_R1
