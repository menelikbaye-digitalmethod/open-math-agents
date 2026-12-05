import OMAStatements.S_oeis_a380494

namespace OMA.R_oeis_a380494_R1

open OMA.S_oeis_a380494

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m})

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ i j : ℕ, 1 ≤ i → i < j → (a i).Prime → (a j).Prime → a i < a j)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a380494.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a380494_R1
