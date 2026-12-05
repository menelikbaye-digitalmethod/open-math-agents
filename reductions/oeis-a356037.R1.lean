import OMAStatements.S_oeis_a356037

namespace OMA.R_oeis_a356037_R1

open OMA.S_oeis_a356037

/-- The proposed least term has the enough-values property. -/
def H1 : Prop := 5 ∈ {m : ℕ | Enough m}

/-- Every term with the enough-values property is at least the proposed least term. -/
def H2 : Prop := ∀ x ∈ {m : ℕ | Enough m}, 5 ≤ x

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a356037.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a356037_R1
