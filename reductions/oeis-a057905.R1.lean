import OMAStatements.S_oeis_a057905

namespace OMA.R_oeis_a057905_R1

open OMA.S_oeis_a057905

/-- The proposed largest positive integer is not a sum of four positive cubes. -/
def H1 : Prop := 7373170279850 ∈ S

/-- Every positive integer that is not a sum of four positive cubes is bounded by the proposed largest one. -/
def H2 : Prop := ∀ n ∈ S, n ≤ 7373170279850

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a057905.main := by
  intro h1 h2
  have hfin : S.Finite := (Set.finite_le_nat 7373170279850).subset fun n hn => h2 n hn
  exact ⟨hfin, ⟨h1, h2⟩⟩

end OMA.R_oeis_a057905_R1
