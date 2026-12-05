import OMAStatements.S_oeis_a188861

namespace OMA.R_oeis_a188861_R1

open OMA.S_oeis_a188861

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  a 1 = 16

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → a n = 27 * n - 13

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a188861.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a188861_R1
