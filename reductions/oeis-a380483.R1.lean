import OMAStatements.S_oeis_a380483

namespace OMA.R_oeis_a380483_R1

open OMA.S_oeis_a380483

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  a 30 = -1

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ n : ℕ, 30 < n → a n ≠ -1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a380483.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a380483_R1
