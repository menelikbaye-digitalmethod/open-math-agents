import OMAStatements.S_oeis_a393029

namespace OMA.R_oeis_a393029_R1

open OMA.S_oeis_a393029

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  ways 1446 = 2

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ n : ℕ, ways n = 2 → n ≤ 1446

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a393029.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a393029_R1
