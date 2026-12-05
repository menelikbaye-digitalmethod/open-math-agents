import OMAStatements.S_oeis_a076870

namespace OMA.R_oeis_a076870_R1

open OMA.S_oeis_a076870

/-- The small dimensions: the first three minimal design sizes. -/
def H1 : Prop := a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 5

/-- The middle dimensions: the next three minimal design sizes. -/
def H2 : Prop := a 3 = 8 ∧ a 4 = 20 ∧ a 5 = 24

/-- The large dimensions: the last three minimal design sizes. -/
def H3 : Prop := a 6 = 42 ∧ a 7 = 48 ∧ a 8 = 96

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a076870.main := by
  intro h1 h2 h3
  exact ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, h3.1, h3.2.1, h3.2.2⟩

end OMA.R_oeis_a076870_R1
