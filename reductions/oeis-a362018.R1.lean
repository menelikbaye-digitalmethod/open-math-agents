import OMAStatements.S_oeis_a362018

namespace OMA.R_oeis_a362018_R1

open OMA.S_oeis_a362018

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  IsTerm 327

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ k : ℕ, 327 < k → ¬ IsTerm k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a362018.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a362018_R1
