import OMAStatements.S_oeis_a343268

namespace OMA.R_oeis_a343268_R1

open OMA.S_oeis_a343268

/-- The proposed greatest term has the binary-square sum obstruction. -/
def H1 : Prop := 1772 ∈ {n : ℕ | ¬ ∃ a b c d : ℕ, IsBinSquare a ∧ IsBinSquare b ∧ IsBinSquare c ∧ IsBinSquare d ∧
      a + b + c + d = n}

/-- Every term with the binary-square sum obstruction is at most `1772`. -/
def H2 : Prop := ∀ n ∈ {n : ℕ | ¬ ∃ a b c d : ℕ, IsBinSquare a ∧ IsBinSquare b ∧ IsBinSquare c ∧ IsBinSquare d ∧
      a + b + c + d = n}, n ≤ 1772

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a343268.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a343268_R1
