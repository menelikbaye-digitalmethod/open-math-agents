import OMAStatements.S_mo_259626
/-! Separate residue-class equidistribution from short-scale obstructions.
Credit: @RGerhardt-Pressmind. -/
namespace OMA.R_mo_259626_R1
def H1 : Prop := OMA.S_mo_259626.LocalBound
def H2 : Prop := OMA.S_mo_259626.ValueGaps
theorem main : H1 → H2 → type_of% @OMA.S_mo_259626.main := And.intro
end OMA.R_mo_259626_R1
