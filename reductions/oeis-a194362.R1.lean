import OMAStatements.S_oeis_a194362

namespace OMA.R_oeis_a194362_R1

open OMA.S_oeis_a194362

/-- The proposed least term has the good-exponent property. -/
def H1 : Prop := (Real.log 1151 / Real.log 95) ∈ goodExponents

/-- Every term with the good-exponent property is at least the proposed least term. -/
def H2 : Prop := ∀ x ∈ goodExponents, (Real.log 1151 / Real.log 95) ≤ x

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a194362.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a194362_R1
