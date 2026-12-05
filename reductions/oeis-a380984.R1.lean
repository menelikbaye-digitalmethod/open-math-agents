import OMAStatements.S_oeis_a380984

namespace OMA.R_oeis_a380984_R1

open OMA.S_oeis_a380984

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  ({k : ℕ | 0 < k ∧ ((10 ^ k + 2) / 6).Prime}.Infinite)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ({k : ℕ | 0 < k ∧ ((2 * 10 ^ k + 1) / 3).Prime}.Infinite)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a380984.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a380984_R1
