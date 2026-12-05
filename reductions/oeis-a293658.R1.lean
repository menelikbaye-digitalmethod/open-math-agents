import OMAStatements.S_oeis_a293658

namespace OMA.R_oeis_a293658_R1

open OMA.S_oeis_a293658

/-- `3121` is itself a base-5 circular prime with not all digits equal. -/
def H1 : Prop := 3121 ∈ {n : ℕ | IsCircularPrime n ∧ ¬ HasEqualDigits n}

/-- Every base-5 circular prime with not all digits equal is at most `3121`. -/
def H2 : Prop := ∀ n ∈ {n : ℕ | IsCircularPrime n ∧ ¬ HasEqualDigits n}, n ≤ 3121

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a293658.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a293658_R1
