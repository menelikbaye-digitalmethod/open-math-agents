import OMAStatements.S_oeis_a076874

namespace OMA.R_oeis_a076874_R1

open OMA.S_oeis_a076874

/-- The proposed score is attained by a trapped walk for every `n ≥ 7`. -/
def H1 : Prop :=
  ∀ n : ℕ, 7 ≤ n → (score n) ∈
    {k : ℕ | ∃ p : List Pt, p.length = n+1 ∧ Walk p ∧ Trapped p ∧ two p = k}

/-- Every trapped-walk score is bounded by the proposed score for every `n ≥ 7`. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∀ k ∈
    {k : ℕ | ∃ p : List Pt, p.length = n+1 ∧ Walk p ∧ Trapped p ∧ two p = k},
    k ≤ score n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a076874.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_oeis_a076874_R1
