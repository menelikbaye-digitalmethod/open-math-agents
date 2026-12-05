import OMAStatements.S_oeis_a231364

namespace OMA.R_oeis_a231364_R1

open OMA.S_oeis_a231364

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  Nat.nth P 8 = 29886159

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  Nat.nth P 9 = 29886160

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a231364.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a231364_R1
