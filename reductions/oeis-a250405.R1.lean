import OMAStatements.S_oeis_a250405

namespace OMA.R_oeis_a250405_R1

open OMA.S_oeis_a250405

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  T 4294967295

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ k : ℕ, T k → k ≤ 4294967295

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a250405.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a250405_R1
