import OMAStatements.S_oeis_a373646

namespace OMA.R_oeis_a373646_R1

open OMA.S_oeis_a373646

/-- The proposed greatest term has the nonrepresentability property. -/
def H1 : Prop := 8541224 ∈ {n : ℕ | 0 < n ∧ ¬ IsRepresentable n}

/-- Every term with the nonrepresentability property is at most `8541224`. -/
def H2 : Prop := ∀ n ∈ {n : ℕ | 0 < n ∧ ¬ IsRepresentable n}, n ≤ 8541224

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a373646.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a373646_R1
