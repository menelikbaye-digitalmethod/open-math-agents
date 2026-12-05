import OMAStatements.S_oeis_a216539

namespace OMA.R_oeis_a216539_R1

open OMA.S_oeis_a216539

/-- The prime `37` has no three-term prime arithmetic progression ending at it. -/
def H1 : Prop := 37 ∈ NoAPPrimes 3

/-- Every prime with no three-term prime arithmetic progression ending at it is at most `37`. -/
def H2 : Prop := ∀ p ∈ NoAPPrimes 3, p ≤ 37

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a216539.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a216539_R1
