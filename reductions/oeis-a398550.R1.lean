import OMAStatements.S_oeis_a398550

namespace OMA.R_oeis_a398550_R1

open OMA.S_oeis_a398550

/-- The greedy maximum occurs among admissible entries for every `n ≥ 4`. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → greedyMaximum n ∈ {m : ℕ | ∃ x : Fin n → ℕ, Admissible x ∧ ∃ i, x i = m}

/-- Every admissible entry is bounded by the greedy maximum for every `n ≥ 4`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ m ∈ {m : ℕ | ∃ x : Fin n → ℕ, Admissible x ∧ ∃ i, x i = m},
    m ≤ greedyMaximum n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a398550.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_oeis_a398550_R1
