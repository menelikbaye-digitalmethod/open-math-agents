import OMAStatements.S_opg_waring_rank_of_determinant

namespace OMA.R_opg_waring_rank_of_determinant_R1

open OMA.S_opg_waring_rank_of_determinant

/-- The proposed least term has the power-sum representation property. -/
def H1 : Prop := 18 ∈ {r : ℕ | HasPowerSum r}

/-- Every term with the power-sum representation property is at least the proposed least term. -/
def H2 : Prop := ∀ x ∈ {r : ℕ | HasPowerSum r}, 18 ≤ x

theorem main : H1 → H2 → type_of% @OMA.S_opg_waring_rank_of_determinant.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_opg_waring_rank_of_determinant_R1
