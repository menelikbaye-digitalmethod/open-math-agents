import OMAStatements.S_oeis_a378424

namespace OMA.R_oeis_a378424_R1

open OMA.S_oeis_a378424

/-- Some sequence represents the Catalan numbers by the specified partial products. -/
def H1 : Prop := ∃ a, represents a

/-- Every representing sequence satisfies the divisibility constraint. -/
def H2 : Prop := ∀ a, represents a → ∀ n, 0 < n → divisor n ∣ a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a378424.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a378424_R1
