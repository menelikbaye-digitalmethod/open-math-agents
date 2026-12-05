import OMAStatements.S_oeis_a262730

namespace OMA.R_oeis_a262730_R1

open OMA.S_oeis_a262730

def H1 : Prop := S.Infinite

def H2 : Prop := T.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262730.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a262730_R1
