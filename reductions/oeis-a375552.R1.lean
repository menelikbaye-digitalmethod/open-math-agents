import OMAStatements.S_oeis_a375552

namespace OMA.R_oeis_a375552_R1

open OMA.S_oeis_a375552

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (Function.Injective c)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (Set.range c = {p : ℕ | p.Prime})

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a375552.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a375552_R1
