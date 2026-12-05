import OMAStatements.S_oeis_a355330

namespace OMA.R_oeis_a355330_R1

open OMA.S_oeis_a355330

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  ({k : ℕ | 0 < k ∧ IsTerm k}.Infinite)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ({k : ℕ | 0 < k ∧ ¬ IsTerm k}.Infinite)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a355330.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a355330_R1
