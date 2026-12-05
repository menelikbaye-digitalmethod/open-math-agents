import OMAStatements.S_oeis_a047239

namespace OMA.R_oeis_a047239_R1

open OMA.S_oeis_a047239

/-- The proposed least value is a candidate for every `n ≥ 2`. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → a n ∈ {m | Cand n m}

/-- Every candidate is bounded below by the proposed least value for every `n ≥ 2`. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → ∀ m ∈ {m | Cand n m}, a n ≤ m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a047239.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_oeis_a047239_R1
