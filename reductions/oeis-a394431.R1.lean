import OMAStatements.S_oeis_a394431

namespace OMA.R_oeis_a394431_R1

open OMA.S_oeis_a394431

/-- The proposed least value belongs to the defining set. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 < n → (n/2+1) ∈ {b | maximizer n b}

/-- Every element of the defining set is bounded below by the proposed least value. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 < n → ∀ m ∈ {b | maximizer n b}, (n/2+1) ≤ m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a394431.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_oeis_a394431_R1
