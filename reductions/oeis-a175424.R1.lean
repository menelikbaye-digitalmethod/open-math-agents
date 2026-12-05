import OMAStatements.S_oeis_a175424

namespace OMA.R_oeis_a175424_R1

open OMA.S_oeis_a175424

/-- The iteration-length value `4` occurs in the sequence. -/
def H1 : Prop := 4 ∈ Set.range a

/-- Every iteration-length value in the sequence is at most `4`. -/
def H2 : Prop := ∀ x ∈ Set.range a, x ≤ 4

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a175424.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a175424_R1
