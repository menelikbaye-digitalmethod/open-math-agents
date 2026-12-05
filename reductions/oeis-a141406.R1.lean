import OMAStatements.S_oeis_a141406

namespace OMA.R_oeis_a141406_R1

open OMA.S_oeis_a141406

/-- `3600` is itself a positive integer belonging to exactly one of the two sequences. -/
def H1 : Prop := 3600 ∈ {n : ℕ | 1 ≤ n ∧ Xor' (P n) (Q n)}

/-- Every positive integer belonging to exactly one of the two sequences is at most `3600`. -/
def H2 : Prop := ∀ n ∈ {n : ℕ | 1 ≤ n ∧ Xor' (P n) (Q n)}, n ≤ 3600

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a141406.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a141406_R1
