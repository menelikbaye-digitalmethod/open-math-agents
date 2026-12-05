import OMAStatements.S_oeis_a376118

namespace OMA.R_oeis_a376118_R1

open OMA.S_oeis_a376118

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (Set.ncard {p : ℕ | IsTerm p ∧ p < 100 ^ 9} = 92)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (Set.ncard {p : ℕ | IsTerm p ∧ p < 100 ^ 10} = 249)

/-- Component 3 of the original conjunction. -/
def H3 : Prop :=
  (Set.ncard {p : ℕ | IsTerm p ∧ p < 100 ^ 11} = 416)

/-- Component 4 of the original conjunction. -/
def H4 : Prop :=
  (Set.ncard {p : ℕ | IsTerm p ∧ p < 100 ^ 12} = 1093)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a376118.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a376118_R1
