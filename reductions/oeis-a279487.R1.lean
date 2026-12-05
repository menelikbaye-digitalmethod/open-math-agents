import OMAStatements.S_oeis_a279487

namespace OMA.R_oeis_a279487_R1

open OMA.S_oeis_a279487

/-- The proposed final zero coefficient occurs at index `64674419`. -/
def H1 : Prop := 64674419 ∈ {k : ℕ | c k = 0}

/-- Every zero-coefficient index is at most `64674419`. -/
def H2 : Prop := ∀ k ∈ {k : ℕ | c k = 0}, k ≤ 64674419

/-- There are exactly `1040799` zero-coefficient indices. -/
def H3 : Prop := Set.ncard {k : ℕ | c k = 0} = 1040799

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a279487.main := by
  intro h1 h2 h3
  exact ⟨⟨h1, h2⟩, h3⟩

end OMA.R_oeis_a279487_R1
