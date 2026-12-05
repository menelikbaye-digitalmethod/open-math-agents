import OMAStatements.S_oeis_a354499

namespace OMA.R_oeis_a354499_R1

open OMA.S_oeis_a354499

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → a n ≤ 18)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (a 326 = 18)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a354499.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a354499_R1
