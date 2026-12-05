import OMAStatements.S_oeis_a345654

namespace OMA.R_oeis_a345654_R1

open OMA.S_oeis_a345654

/-- Every qualifying cell outside the two explicit exceptions lies in one of the listed regions. -/
def H1 : Prop :=
  ∀ i, HasFive i → label i ≠ 1 → label i ≠ 15 → InRegion i

/-- It suffices to find infinitely many qualifying cells within the two indicated regions. -/
def H2 : Prop :=
  {i : ℕ | InRegion i ∧ HasFive i}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a345654.main := by
  intro h₁ h₂
  exact ⟨h₂.mono (fun _ hi => hi.2), h₁⟩

end OMA.R_oeis_a345654_R1
