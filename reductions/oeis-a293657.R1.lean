import OMAStatements.S_oeis_a293657

namespace OMA.R_oeis_a293657_R1

open OMA.S_oeis_a293657

/-- `1013` is itself a circular prime whose digits are not all equal. -/
def H1 : Prop := 1013 ∈ {n : ℕ | IsCircularPrime n ∧ ¬ HasEqualDigits n}

/-- Every circular prime whose digits are not all equal is at most `1013`. -/
def H2 : Prop := ∀ n ∈ {n : ℕ | IsCircularPrime n ∧ ¬ HasEqualDigits n}, n ≤ 1013

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a293657.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a293657_R1
