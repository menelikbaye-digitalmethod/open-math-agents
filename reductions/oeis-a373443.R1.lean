import OMAStatements.S_oeis_a373443

namespace OMA.R_oeis_a373443_R1

open OMA.S_oeis_a373443

/-- The proposed largest term is indeed exceptional. -/
def H1 : Prop := 1332329 ∈ S

/-- Every exceptional positive integer is bounded by the proposed largest term. -/
def H2 : Prop := ∀ n ∈ S, n ≤ 1332329

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a373443.main := by
  intro h1 h2
  have hfin : S.Finite := (Set.finite_le_nat 1332329).subset fun n hn => h2 n hn
  exact ⟨hfin, ⟨h1, h2⟩⟩

end OMA.R_oeis_a373443_R1
