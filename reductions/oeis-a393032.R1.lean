import OMAStatements.S_oeis_a393032

namespace OMA.R_oeis_a393032_R1

open OMA.S_oeis_a393032

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  ways 2879 = 5

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ n : ℕ, ways n = 5 → n ≤ 2879

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a393032.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a393032_R1
