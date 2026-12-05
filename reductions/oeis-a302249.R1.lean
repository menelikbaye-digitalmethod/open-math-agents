import OMAStatements.S_oeis_a302249

namespace OMA.R_oeis_a302249_R1

open OMA.S_oeis_a302249

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  a 14 = 63

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ n, 1 ≤ n → Odd (a n) → a n ≤ 63

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a302249.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a302249_R1
