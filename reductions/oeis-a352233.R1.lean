import OMAStatements.S_oeis_a352233

namespace OMA.R_oeis_a352233_R1

open OMA.S_oeis_a352233

/-- The proposed greatest term has having exactly ten Goldbach representations. -/
def H1 : Prop := 632 ∈ {n : ℕ | (goldbachReps n).card = 10}

/-- Every term with having exactly ten Goldbach representations is at most `632`. -/
def H2 : Prop := ∀ n ∈ {n : ℕ | (goldbachReps n).card = 10}, n ≤ 632

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a352233.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a352233_R1
