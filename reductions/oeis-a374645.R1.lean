import OMAStatements.S_oeis_a374645

namespace OMA.R_oeis_a374645_R1

open OMA.S_oeis_a374645

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i = a j → i = j)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a374645.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a374645_R1
