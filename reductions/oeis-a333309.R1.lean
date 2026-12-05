import OMAStatements.S_oeis_a333309

namespace OMA.R_oeis_a333309_R1

open OMA.S_oeis_a333309

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  FibGaps S

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  FibGaps T

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a333309.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a333309_R1
