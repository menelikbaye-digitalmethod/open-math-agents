import OMAStatements.S_oeis_a049486

namespace OMA.R_oeis_a049486_R1

open OMA.S_oeis_a049486

/-- The proposed maximum length is attained for every `n > 2`. -/
def H1 : Prop := ∀ n : ℕ, 2 < n → answer n ∈ lengths n

/-- Every length is bounded by the proposed maximum for every `n > 2`. -/
def H2 : Prop := ∀ n : ℕ, 2 < n → ∀ m ∈ lengths n, m ≤ answer n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a049486.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_oeis_a049486_R1
