import OMAStatements.S_oeis_a335250

namespace OMA.R_oeis_a335250_R1

open OMA.S_oeis_a335250

/-- The proposed greatest term has the doubling equality. -/
def H1 : Prop := 11749 ∈ {m : ℕ | 1 ≤ m ∧ 2 * G (2 * m) = G (4 * m)}

/-- Every term with the doubling equality is at most `11749`. -/
def H2 : Prop := ∀ n ∈ {m : ℕ | 1 ≤ m ∧ 2 * G (2 * m) = G (4 * m)}, n ≤ 11749

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a335250.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a335250_R1
