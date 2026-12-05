import OMAStatements.S_oeis_a373616

namespace OMA.R_oeis_a373616_R1

open OMA.S_oeis_a373616

/-- The exceptional set is finite and contains the proposed largest term. -/
def H1 : Prop := S.Finite ∧ 1612172 ∈ S

/-- Every exceptional positive integer is bounded by the proposed largest term. -/
def H2 : Prop := ∀ n ∈ S, n ≤ 1612172

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a373616.main := by
  intro h1 h2
  exact ⟨h1.1, ⟨h1.2, h2⟩⟩

end OMA.R_oeis_a373616_R1
