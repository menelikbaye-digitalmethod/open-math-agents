import OMAStatements.S_oeis_a390380

namespace OMA.R_oeis_a390380_R1

open OMA.S_oeis_a390380

/-- The proposed greatest term has the exceptional property. -/
def H1 : Prop := 6563 ∈ exceptions

/-- Every term with the exceptional property is at most `6563`. -/
def H2 : Prop := ∀ n ∈ exceptions, n ≤ 6563

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a390380.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a390380_R1
