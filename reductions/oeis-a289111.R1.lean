import OMAStatements.S_oeis_a289111

namespace OMA.R_oeis_a289111_R1

open OMA.S_oeis_a289111

/-- The proposed least term has the good-even property. -/
def H1 : Prop := 444813635232 ∈ {m : ℕ | goodEven m}

/-- Every term with the good-even property is at least the proposed least term. -/
def H2 : Prop := ∀ x ∈ {m : ℕ | goodEven m}, 444813635232 ≤ x

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a289111.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a289111_R1
