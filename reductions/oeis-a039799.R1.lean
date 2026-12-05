import OMAStatements.S_oeis_a039799

namespace OMA.R_oeis_a039799_R1

open OMA.S_oeis_a039799

/-- The proposed maximum common-sum count is attained for every sufficiently large `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 14 ≤ n → (2 * n - 11) ∈ commonSumCounts n

/-- Every common-sum count is bounded by the proposed maximum for every sufficiently large `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 14 ≤ n → ∀ m ∈ commonSumCounts n, m ≤ 2 * n - 11

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a039799.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_oeis_a039799_R1
