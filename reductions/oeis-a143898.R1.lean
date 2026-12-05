import OMAStatements.S_oeis_a143898

namespace OMA.R_oeis_a143898_R1

open OMA.S_oeis_a143898

/-- The proposed least term has the prime-in-every-interval property. -/
def H1 : Prop := (Real.log 1151 / Real.log 95) ∈ {K : ℝ | PrimeInEveryInterval K}

/-- Every term with the prime-in-every-interval property is at least the proposed least term. -/
def H2 : Prop := ∀ x ∈ {K : ℝ | PrimeInEveryInterval K}, (Real.log 1151 / Real.log 95) ≤ x

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a143898.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a143898_R1
