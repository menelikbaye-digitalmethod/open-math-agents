import OMAStatements.S_oeis_a243977

namespace OMA.R_oeis_a243977_R1

open OMA.S_oeis_a243977

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  a 53 = 0

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  a 71 = 0

/-- Component 3 of the original conjunction. -/
def H3 : Prop :=
  a 77 = 0

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a243977.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a243977_R1
