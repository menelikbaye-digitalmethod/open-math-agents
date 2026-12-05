import OMAStatements.S_oeis_a014120

namespace OMA.R_oeis_a014120_R1

open OMA.S_oeis_a014120

/-- The explicit candidate has multiplicative persistence twenty-one. -/
def H1 : Prop := HasPersistence N21 21

/-- No smaller number has multiplicative persistence twenty-one. -/
def H2 : Prop := ∀ m < N21, ¬ HasPersistence m 21

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a014120.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a014120_R1
