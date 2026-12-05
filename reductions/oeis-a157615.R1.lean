import OMAStatements.S_oeis_a157615

namespace OMA.R_oeis_a157615_R1

open OMA.S_oeis_a157615

/-- The proposed walk length is attained for every positive `n`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → wf n ∈ lengths n

/-- Every walk length is bounded by the proposed length for every positive `n`. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → ∀ m ∈ lengths n, m ≤ wf n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a157615.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_oeis_a157615_R1
