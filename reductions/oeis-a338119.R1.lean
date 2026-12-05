import OMAStatements.S_oeis_a338119

namespace OMA.R_oeis_a338119_R1

open OMA.S_oeis_a338119

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  S.ncard = 124

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  IsGreatest S 10839

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338119.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a338119_R1
