import OMAStatements.S_oeis_a393331

namespace OMA.R_oeis_a393331_R1

open OMA.S_oeis_a393331

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ k : ℕ, OMA.S_oeis_a393331.dist k ≠ 0)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ k : ℕ, OMA.S_oeis_a393331.dist k < ε)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a393331.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a393331_R1
