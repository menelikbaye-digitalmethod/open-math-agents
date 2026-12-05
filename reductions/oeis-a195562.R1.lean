import OMAStatements.S_oeis_a195562

namespace OMA.R_oeis_a195562_R1

open OMA.S_oeis_a195562

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  recurrence

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  generatingFunction

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a195562.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a195562_R1
