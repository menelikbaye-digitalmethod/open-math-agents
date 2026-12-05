import OMAStatements.S_oeis_a390761

namespace OMA.R_oeis_a390761_R1

open OMA.S_oeis_a390761

/-- The proposed value is a valid representative of `709`. -/
def H1 : Prop := 707777779779 ∈ {k : ℕ | Valid 709 k}

/-- No smaller valid representative of `709` exists. -/
def H2 : Prop := ∀ k ∈ {k : ℕ | Valid 709 k}, 707777779779 ≤ k

/-- Every least valid representative is at most the proposed maximum. -/
def H3 : Prop :=
  ∀ n k : ℕ, 0 < n → IsLeast {j : ℕ | Valid n j} k → k ≤ 707777779779

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a390761.main := by
  intro h1 h2 h3
  exact ⟨⟨h1, h2⟩, h3⟩

end OMA.R_oeis_a390761_R1
