import OMAStatements.S_oeis_a365938

namespace OMA.R_oeis_a365938_R1

open OMA.S_oeis_a365938

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ k : ℕ, G k 0 = if Even k then 1 else 0)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ k : ℕ, G k 1 = 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a365938.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a365938_R1
