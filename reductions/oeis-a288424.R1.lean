import OMAStatements.S_oeis_a288424

namespace OMA.R_oeis_a288424_R1

open OMA.S_oeis_a288424

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, 0 ≤ a n)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ M : ℤ, ∃ n : ℕ, M ≤ a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a288424.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a288424_R1
