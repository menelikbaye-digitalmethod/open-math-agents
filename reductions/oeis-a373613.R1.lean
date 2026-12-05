import OMAStatements.S_oeis_a373613

namespace OMA.R_oeis_a373613_R1

open OMA.S_oeis_a373613

/-- The proposed largest positive integer is not a practical number plus a decagonal number. -/
def H1 : Prop := 13613213 ∈ S

/-- Every positive integer that is not a practical number plus a decagonal number is bounded by
the proposed largest one. -/
def H2 : Prop := ∀ n ∈ S, n ≤ 13613213

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a373613.main := by
  intro h1 h2
  have hfin : S.Finite := (Set.finite_le_nat 13613213).subset fun n hn => h2 n hn
  exact ⟨hfin, ⟨h1, h2⟩⟩

end OMA.R_oeis_a373613_R1
