import OMAStatements.S_oeis_a392059

namespace OMA.R_oeis_a392059_R1

open OMA.S_oeis_a392059

/-- The proposed least value belongs to the defining set. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → (a n) ∈ {k : ℕ | IsPeriod n k}

/-- Every element of the defining set is bounded below by the proposed least value. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ m ∈ {k : ℕ | IsPeriod n k}, (a n) ≤ m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a392059.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_oeis_a392059_R1
