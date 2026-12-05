import OMAStatements.S_oeis_a285681

namespace OMA.R_oeis_a285681_R1

open OMA.S_oeis_a285681

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  1 / t + 1 / u + 1 / v = 1

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → a n - a (n - 1) = 1 ∨ a n - a (n - 1) = 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a285681.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a285681_R1
