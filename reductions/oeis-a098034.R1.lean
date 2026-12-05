import OMAStatements.S_oeis_a098034

namespace OMA.R_oeis_a098034_R1

open OMA.S_oeis_a098034

/-- The proposed least term has the insolite-digit property. -/
def H1 : Prop := 1111111111131111131111111111175 ∈ {n : ℕ | IsInsolite n ∧ 5 ∈ Nat.digits 10 n}

/-- Every term with the insolite-digit property is at least the proposed least term. -/
def H2 : Prop := ∀ x ∈ {n : ℕ | IsInsolite n ∧ 5 ∈ Nat.digits 10 n}, 1111111111131111131111111111175 ≤ x

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a098034.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a098034_R1
