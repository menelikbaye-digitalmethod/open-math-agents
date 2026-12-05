import OMAStatements.S_mo_188253
/-! Counting the blocks from a certified recombination space.
Credit: @RGerhardt-Pressmind. -/
open OMA.S_mo_188253
namespace OMA.R_mo_188253_R1
def H1 : Prop := RankFormula
def H2 : Prop := PolyTimeCount
theorem main : H1 → H2 → type_of% @OMA.S_mo_188253.main :=
  fun hRank hTime => ⟨hTime,hRank⟩
end OMA.R_mo_188253_R1
