import OMAStatements.S_oeis_a293659

namespace OMA.R_oeis_a293659_R1

open OMA.S_oeis_a293659

/-- The proposed greatest term has the circular-prime property. -/
def H1 : Prop := 211 ∈ {n : ℕ | IsCircularPrime n ∧ ¬ HasEqualDigits n}

/-- Every term with the circular-prime property is at most `211`. -/
def H2 : Prop := ∀ n ∈ {n : ℕ | IsCircularPrime n ∧ ¬ HasEqualDigits n}, n ≤ 211

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a293659.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a293659_R1
