import OMAStatements.S_oeis_a293660

namespace OMA.R_oeis_a293660_R1

open OMA.S_oeis_a293660

/-- The proposed greatest term has the circular-prime property. -/
def H1 : Prop := 13143449029 ∈ {n : ℕ | IsCircularPrime n ∧ ¬ HasEqualDigits n}

/-- Every term with the circular-prime property is at most `13143449029`. -/
def H2 : Prop := ∀ n ∈ {n : ℕ | IsCircularPrime n ∧ ¬ HasEqualDigits n}, n ≤ 13143449029

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a293660.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a293660_R1
