import OMAStatements.S_oeis_a258173

namespace OMA.R_oeis_a258173_R1

open OMA.S_oeis_a258173

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  a 0 = 1

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → a n = table (n-1) 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a258173.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a258173_R1
