import OMAStatements.S_oeis_a306589

namespace OMA.R_oeis_a306589_R1

open OMA.S_oeis_a306589

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  a 5 = 2581

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  a 6 = 27438

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306589.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a306589_R1
