import OMAStatements.S_oeis_a289740

namespace OMA.R_oeis_a289740_R1

open OMA.S_oeis_a289740

/-- The prime 31 itself has a missing sum-of-three-sixth-powers residue. -/
def H1 : Prop := 31 ∈ {p : ℕ | p.Prime ∧ HasMissingResidue p}

/-- Every prime with a missing sum-of-three-sixth-powers residue is at most 31. -/
def H2 : Prop := ∀ p ∈ {p : ℕ | p.Prime ∧ HasMissingResidue p}, p ≤ 31

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a289740.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a289740_R1
