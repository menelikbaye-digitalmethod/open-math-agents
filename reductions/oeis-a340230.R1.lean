import OMAStatements.S_oeis_a340230

namespace OMA.R_oeis_a340230_R1

open OMA.S_oeis_a340230

/-- The proposed least term has the base-7 goodness property. -/
def H1 : Prop := 213536830501 ∈ {m : ℕ | 1 ≤ m ∧ Good 7 m}

/-- Every term with the base-7 goodness property is at least the proposed least term. -/
def H2 : Prop := ∀ x ∈ {m : ℕ | 1 ≤ m ∧ Good 7 m}, 213536830501 ≤ x

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a340230.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a340230_R1
