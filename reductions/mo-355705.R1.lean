import OMAStatements.S_mo_355705

/-! Separate the two independent comparisons in the original question. -/
namespace OMA.R_mo_355705_R1

def H1 : Prop := OMA.S_mo_355705.minimaQuestion

def H2 : Prop := OMA.S_mo_355705.maximaQuestion

theorem main : H1 → H2 → type_of% @OMA.S_mo_355705.main := by
  exact And.intro

end OMA.R_mo_355705_R1
