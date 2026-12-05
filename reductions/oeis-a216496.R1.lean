import OMAStatements.S_oeis_a216496

namespace OMA.R_oeis_a216496_R1

open OMA.S_oeis_a216496

/-- The finite computation identifying the twenty-fifth term. -/
def H1 : Prop := a 25 = 557

/-- The unbounded maximality assertion. -/
def H2 : Prop := ∀ p : ℕ, IsTerm p → p ≤ 557

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a216496.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a216496_R1
