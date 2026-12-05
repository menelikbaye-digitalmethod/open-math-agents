import OMAStatements.S_oeis_a289760

namespace OMA.R_oeis_a289760_R1

open OMA.S_oeis_a289760

/-- The prime 13 itself has a missing sum-of-four-sixth-powers residue. -/
def H1 : Prop := 13 ∈ {p : ℕ | p.Prime ∧ HasMissingResidue p}

/-- Every prime with a missing sum-of-four-sixth-powers residue is at most 13. -/
def H2 : Prop := ∀ p ∈ {p : ℕ | p.Prime ∧ HasMissingResidue p}, p ≤ 13

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a289760.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a289760_R1
