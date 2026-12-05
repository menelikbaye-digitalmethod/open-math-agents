import OMAStatements.S_oeis_a352241

namespace OMA.R_oeis_a352241_R1

open OMA.S_oeis_a352241

/-- The proposed maximum cardinality is attained for every positive `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → proposed n ∈ {k : ℕ | ∃ s : Finset (Square n), valid s ∧ s.card=k}

/-- Every valid cardinality is bounded by the proposed maximum for every positive `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ k ∈ {k : ℕ | ∃ s : Finset (Square n), valid s ∧ s.card=k}, k ≤ proposed n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a352241.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_oeis_a352241_R1
