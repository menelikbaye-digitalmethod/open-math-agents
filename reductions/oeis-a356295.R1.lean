import OMAStatements.S_oeis_a356295

namespace OMA.R_oeis_a356295_R1

open OMA.S_oeis_a356295

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  {n : ℕ | InSeq n ∧ ¬ ∃ m : ℕ, n = m ^ 3}.Finite

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  {n : ℕ | InSeq n ∧ ¬ ∃ m : ℕ, n = m ^ 3}.ncard = 6195

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a356295.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a356295_R1
