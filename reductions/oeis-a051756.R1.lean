import OMAStatements.S_oeis_a051756

namespace OMA.R_oeis_a051756_R1

open OMA.S_oeis_a051756

/-- The proposed maximum square-packing cardinality is attained for every `n ≥ 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (2 * ((6 * n - 2) / 5)) ∈ {k : ℕ | ∃ s : Finset (Square n), valid s ∧ s.card = k}

/-- Every square-packing cardinality is bounded by the proposed maximum for every `n ≥ 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∀ k ∈ {k : ℕ | ∃ s : Finset (Square n), valid s ∧ s.card = k},
      k ≤ 2 * ((6 * n - 2) / 5)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a051756.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_oeis_a051756_R1
