import OMAStatements.S_oeis_a373860

namespace OMA.R_oeis_a373860_R1

open OMA.S_oeis_a373860

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m})

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ({n | 1 ≤ n ∧ a n = n} = ({1, 2, 3, 4, 16, 32, 124} : Set ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a373860.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a373860_R1
