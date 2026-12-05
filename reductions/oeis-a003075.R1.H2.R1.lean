import OMAReductions.R_oeis_a003075_R1

namespace OMA.R_oeis_a003075_R1_H2_R1

open OMA.S_oeis_a003075

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (45 ≤ minSize 13)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (51 ≤ minSize 14)

/-- Component 3 of the original conjunction. -/
def H3 : Prop :=
  (56 ≤ minSize 15)

/-- Component 4 of the original conjunction. -/
def H4 : Prop :=
  (60 ≤ minSize 16)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a003075_R1.H2 := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a003075_R1_H2_R1
