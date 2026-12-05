import OMAStatements.S_oeis_a262731

namespace OMA.R_oeis_a262731_R1

open OMA.S_oeis_a262731

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (S 2).Infinite

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → (S n).Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262731.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a262731_R1
