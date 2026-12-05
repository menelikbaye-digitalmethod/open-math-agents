import OMAStatements.S_oeis_a014701

namespace OMA.R_oeis_a014701_R1

open OMA.S_oeis_a014701

/-- The Chandah value is attained by a valid decomposition for every `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, chandah (n + 1) ∈
    {k : ℕ | ∃ s : List ℕ, validSteps s ∧ s.sum = n ∧ s.length = k}

/-- Every valid decomposition length is bounded below by the Chandah value. -/
def H2 : Prop :=
  ∀ n : ℕ, ∀ k ∈ {k : ℕ | ∃ s : List ℕ, validSteps s ∧ s.sum = n ∧ s.length = k},
    chandah (n + 1) ≤ k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a014701.main := by
  intro h1 h2 n
  exact ⟨h1 n, fun m hm => h2 n m hm⟩

end OMA.R_oeis_a014701_R1
