import OMAStatements.S_oeis_a260113

namespace OMA.R_oeis_a260113_R1

open OMA.S_oeis_a260113

/-- The proposed maximum queen count is attained for every `n ≥ 6`. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → (4 * n / 3) ∈
    {k : ℕ | ∃ queens : Finset (Fin n × Fin n), valid queens ∧ queens.card = k}

/-- Every valid queen count is bounded by the proposed maximum for every `n ≥ 6`. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ k ∈
    {k : ℕ | ∃ queens : Finset (Fin n × Fin n), valid queens ∧ queens.card = k},
    k ≤ 4 * n / 3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a260113.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_oeis_a260113_R1
