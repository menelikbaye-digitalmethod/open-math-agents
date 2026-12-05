import OMAStatements.S_oeis_a373998

namespace OMA.R_oeis_a373998_R1

open OMA.S_oeis_a373998

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  ({n : ℕ | 1 ≤ n ∧ a n = n} = {1, 2, 3, 8, 45, 51})

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → (a i).Prime → (a j).Prime → a i < a j → i < j)

/-- Component 3 of the original conjunction. -/
def H3 : Prop :=
  (Set.BijOn a {n : ℕ | 1 ≤ n} {n : ℕ | 1 ≤ n})

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a373998.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a373998_R1
