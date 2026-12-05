import OMAStatements.S_oeis_a318698

namespace OMA.R_oeis_a318698_R1

open OMA.S_oeis_a318698

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  Function.Bijective (a 0)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  Function.Bijective (a 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a318698.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a318698_R1
