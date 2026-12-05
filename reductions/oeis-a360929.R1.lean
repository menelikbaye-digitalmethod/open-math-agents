import OMAStatements.S_oeis_a360929

namespace OMA.R_oeis_a360929_R1

open OMA.S_oeis_a360929

/-- The proposed greatest term has the odd nonrepresentability property. -/
def H1 : Prop := 1446377 ∈ {n : ℕ | Odd n ∧ ¬ Representable n}

/-- Every term with the odd nonrepresentability property is at most `1446377`. -/
def H2 : Prop := ∀ n ∈ {n : ℕ | Odd n ∧ ¬ Representable n}, n ≤ 1446377

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a360929.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a360929_R1
