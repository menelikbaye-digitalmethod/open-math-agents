import OMAStatements.S_oeis_a381678

namespace OMA.R_oeis_a381678_R1

open OMA.S_oeis_a381678
open Classical

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (a 18622 = -1)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (a 62206 = -1)

/-- Component 3 of the original conjunction. -/
def H3 : Prop :=
  (a 74453 = -1)

/-- Component 4 of the original conjunction. -/
def H4 : Prop :=
  (a 133125 = -1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a381678.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a381678_R1
