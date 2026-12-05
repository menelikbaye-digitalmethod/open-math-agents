import OMAStatements.S_oeis_a011848

namespace OMA.R_oeis_a011848_R1

open OMA.S_oeis_a011848

/-- The proposed maximum index belongs to the candidate set. -/
def H1 : Prop := a 2 ∈ candidates 2

/-- Every candidate index is bounded by the proposed maximum. -/
def H2 : Prop := ∀ k ∈ candidates 2, k ≤ a 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a011848.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a011848_R1
