import OMAStatements.S_oeis_a389835

namespace OMA.R_oeis_a389835_R1

open OMA.S_oeis_a389835

/-- The finite computation exhibiting the largest term. -/
def H1 : Prop := 4366 ∈ S

/-- The unbounded upper-bound assertion. -/
def H2 : Prop := ∀ k ∈ S, k ≤ 4366

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a389835.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a389835_R1
