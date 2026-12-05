import OMAStatements.S_oeis_a356026

namespace OMA.R_oeis_a356026_R1

open OMA.S_oeis_a356026

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ m, 0 < m → (∃ n, a n = m) ∧ ∃ n, b n = m)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ({n | a n < b n}.Infinite)

/-- Component 3 of the original conjunction. -/
def H3 : Prop :=
  ({n | b n < a n}.Infinite)

/-- Component 4 of the original conjunction. -/
def H4 : Prop :=
  ({n | a n = b n}.Infinite)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a356026.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a356026_R1
