import OMAStatements.S_oeis_a325116

namespace OMA.R_oeis_a325116_R1

open OMA.S_oeis_a325116

/-- The run length `15` occurs at the specified parameter. -/
def H1 : Prop := 15 ∈ runLengths 24

/-- Every run length at the specified parameter is at most `15`. -/
def H2 : Prop := ∀ n ∈ runLengths 24, n ≤ 15

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a325116.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a325116_R1
