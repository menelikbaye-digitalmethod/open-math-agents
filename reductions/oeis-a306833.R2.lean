import OMAStatements.S_oeis_a306833

namespace OMA.R_oeis_a306833_R2

open OMA.S_oeis_a306833

/-- Every starting value through 2000 has a terminating orbit. -/
def H1 : Prop := ∀ c : ℕ, c ≤ 2000 → ∃ n : ℕ, Even (next^[n] c)

/-- The termination conjecture above the verified cutoff. -/
def H2 : Prop := ∀ c : ℕ, 2000 < c → ∃ n : ℕ, Even (next^[n] c)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306833.main := by
  intro small large c _
  rcases le_or_gt c 2000 with h | h
  · exact small c h
  · exact large c h

end OMA.R_oeis_a306833_R2
