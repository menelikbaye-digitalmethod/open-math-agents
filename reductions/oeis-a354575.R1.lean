import OMAStatements.S_oeis_a354575

namespace OMA.R_oeis_a354575_R1

open OMA.S_oeis_a354575

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  ({n : ℕ | 1 ≤ n ∧ a n = n} = {1, 2, 8, 35})

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (Set.BijOn a {n : ℕ | 1 ≤ n} {n : ℕ | 1 ≤ n})

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a354575.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a354575_R1
