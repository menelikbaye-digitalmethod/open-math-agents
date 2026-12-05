import OMAStatements.S_oeis_a399797

namespace OMA.R_oeis_a399797_R1

open OMA.S_oeis_a399797

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, 2 ≤ n → ∃ t : ℕ, (step 2)^[t] n = 4 ∨ (step 2)^[t] n = 5)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∃ k n : ℕ, 0 < k ∧ 2 ≤ n ∧
      ∀ B : ℕ, ∃ T : ℕ, ∀ t : ℕ, T ≤ t → B < (step k)^[t] n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399797.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a399797_R1
