import OMAStatements.S_oeis_a307542

namespace OMA.R_oeis_a307542_R1

open OMA.S_oeis_a307542

/-- `63274` is itself an even integer whose least Goldbach prime satisfies the quadratic bound. -/
def H1 : Prop := 63274 ∈ S

/-- Every even integer whose least Goldbach prime satisfies the quadratic bound is at most `63274`. -/
def H2 : Prop := ∀ k ∈ S, k ≤ 63274

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a307542.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a307542_R1
