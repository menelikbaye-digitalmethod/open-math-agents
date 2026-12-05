import OMAStatements.S_oeis_a395523

namespace OMA.R_oeis_a395523_R1

open OMA.S_oeis_a395523

def H1 : Prop := conjectureOne

def H2 : Prop := conjectureTwo

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a395523.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a395523_R1
