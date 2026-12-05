import OMAStatements.S_oeis_a085577

namespace OMA.R_oeis_a085577_R1

open OMA.S_oeis_a085577

/-- The proposed maximum separated-set cardinality is attained for every admissible `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≠ 5 → ((n ^ 2 + 4) / 5) ∈
    {k : ℕ | ∃ S : Finset (Fin n × Fin n), S.card = k ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 3 ≤ manhattan x y}

/-- Every separated-set cardinality is bounded by the proposed maximum for every admissible `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≠ 5 → ∀ k ∈
    {k : ℕ | ∃ S : Finset (Fin n × Fin n), S.card = k ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 3 ≤ manhattan x y},
    k ≤ (n ^ 2 + 4) / 5

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a085577.main := by
  intro h1 h2 n hn hn5
  exact ⟨h1 n hn hn5, fun m hm => h2 n hn hn5 m hm⟩

end OMA.R_oeis_a085577_R1
