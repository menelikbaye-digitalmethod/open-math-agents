import OMAStatements.S_oeis_a370500

namespace OMA.R_oeis_a370500_R1

open OMA.S_oeis_a370500

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m})

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ({n : ℕ | 1 ≤ n ∧ n ≤ 3998 ∧ a n = n} = ({1, 2, 4, 56, 72, 138, 200, 438, 500, 540, 590, 3998} : Set ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a370500.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a370500_R1
