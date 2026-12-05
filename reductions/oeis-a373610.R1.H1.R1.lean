import OMAReductions.R_oeis_a373610_R1

namespace OMA.R_oeis_a373610_R1_H1_R1

open OMA.S_oeis_a373610

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (S.Finite)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (4005819 ∈ S)

theorem main : H1 → H2 → OMA.R_oeis_a373610_R1.H1 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a373610_R1_H1_R1
