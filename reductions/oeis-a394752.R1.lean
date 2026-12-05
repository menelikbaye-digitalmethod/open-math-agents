import OMAStatements.S_oeis_a394752

namespace OMA.R_oeis_a394752_R1

open OMA.S_oeis_a394752

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  G 286 = 0

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ n : ℕ, 287 ≤ n → G n ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a394752.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a394752_R1
