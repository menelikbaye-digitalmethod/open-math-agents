import OMAStatements.S_oeis_a396363

namespace OMA.R_oeis_a396363_R1

open OMA.S_oeis_a396363

/-- The proposed greatest term has the other-base record property. -/
def H1 : Prop := 65664 ∈ {n : ℕ | OtherBaseRecord n}

/-- Every term with the other-base record property is at most `65664`. -/
def H2 : Prop := ∀ n ∈ {n : ℕ | OtherBaseRecord n}, n ≤ 65664

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a396363.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a396363_R1
