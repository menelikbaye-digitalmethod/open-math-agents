import OMAStatements.S_oeis_a254130

namespace OMA.R_oeis_a254130_R1

open OMA.S_oeis_a254130

/-- `16` is itself an exclusionary factorial index. -/
def H1 : Prop := 16 ∈ {n : ℕ | ExclusionaryFactorial n}

/-- Every exclusionary factorial index is at most `16`. -/
def H2 : Prop := ∀ n ∈ {n : ℕ | ExclusionaryFactorial n}, n ≤ 16

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a254130.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a254130_R1
