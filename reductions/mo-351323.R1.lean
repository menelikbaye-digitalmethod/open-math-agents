import OMAStatements.S_mo_351323

/-! The original MathOverflow post asks two independent questions. H1 is the
global-dimension inequality, H2 is the sharp maximum in the quasi-hereditary case. -/
namespace OMA.R_mo_351323_R1

def H1 : Prop := OMA.S_mo_351323.globalDimensionQuestion

def H2 : Prop := OMA.S_mo_351323.maximumQuestion

theorem main : H1 → H2 → type_of% @OMA.S_mo_351323.main := by
  exact And.intro

end OMA.R_mo_351323_R1
