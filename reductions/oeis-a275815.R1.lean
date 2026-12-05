import OMAStatements.S_oeis_a275815

namespace OMA.R_oeis_a275815_R1

open OMA.S_oeis_a275815

/-- The proposed maximum move count is attained for every `n ≥ 6`. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → (8*(n-2)^2) ∈ {m : ℕ | ∃ s : Finset (Square n), moves s = m}

/-- Every move count is bounded by the proposed maximum for every `n ≥ 6`. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ m ∈ {m : ℕ | ∃ s : Finset (Square n), moves s = m}, m ≤ 8*(n-2)^2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275815.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_oeis_a275815_R1
