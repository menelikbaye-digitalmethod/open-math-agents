import OMAStatements.S_oeis_a085061

namespace OMA.R_oeis_a085061_R1

open OMA.S_oeis_a085061

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, a n < a (n + 5))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  Function.Injective a

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a085061.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a085061_R1
