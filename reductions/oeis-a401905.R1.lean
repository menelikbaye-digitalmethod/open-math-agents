import OMAStatements.S_oeis_a401905

namespace OMA.R_oeis_a401905_R1

open OMA.S_oeis_a401905

/-- The proposed least term has the fusible-number property. -/
def H1 : Prop := (5 / 2 + 1 / 2 ^ 51 : ℚ) ∈ {x : ℚ | Fusible x ∧ 5 / 2 < x}

/-- Every term with the fusible-number property is at least the proposed least term. -/
def H2 : Prop := ∀ x ∈ {x : ℚ | Fusible x ∧ 5 / 2 < x}, (5 / 2 + 1 / 2 ^ 51 : ℚ) ≤ x

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401905.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a401905_R1
