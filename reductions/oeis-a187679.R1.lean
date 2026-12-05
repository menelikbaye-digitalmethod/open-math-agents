import OMAStatements.S_oeis_a187679

namespace OMA.R_oeis_a187679_R1

open OMA.S_oeis_a187679

/-- The proposed covering number is coverable for every `n ≥ 3`. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → (2 * n - 2) ∈ {k : ℕ | Coverable n k}

/-- Every coverable number is bounded below by the proposal for every `n ≥ 3`. -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n → ∀ k ∈ {k : ℕ | Coverable n k}, 2 * n - 2 ≤ k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a187679.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_oeis_a187679_R1
