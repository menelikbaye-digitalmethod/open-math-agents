import OMAStatements.S_oeis_a082991

namespace OMA.R_oeis_a082991_R1

open OMA.S_oeis_a082991

/-- Every positive index has an ultimate period. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, IsUltimatePeriod n p

/-- Every positive even number occurs as a least ultimate period. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → Even m → ∃ n : ℕ, 1 ≤ n ∧ IsLeast {p : ℕ | IsUltimatePeriod n p} m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a082991.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a082991_R1
