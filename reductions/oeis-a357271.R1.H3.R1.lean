import OMAReductions.R_oeis_a357271_R1

-- Reduction oeis-a357271.R1.H3.R1 of step oeis-a357271.R1.H3
-- Credit: @eilamc14

namespace OMA.R_oeis_a357271_R1_H3_R1

open OMA.S_oeis_a357271

/-- The six-by-six case has an independent Lean certificate by Xiu. -/
def H1 : Prop := ∀ I : Instance 6, numStable I ≤ 48

/-- The remaining conjectural upper bounds. -/
def H2 : Prop :=
  (∀ I : Instance 8, numStable I ≤ 268) ∧
  (∀ I : Instance 10, numStable I ≤ 1000) ∧
  (∀ I : Instance 12, numStable I ≤ 6472) ∧
  (∀ I : Instance 16, numStable I ≤ 195472)

theorem main : H1 → H2 → OMA.R_oeis_a357271_R1.H3 := by
  intro h6 hrest
  exact ⟨h6, hrest⟩

end OMA.R_oeis_a357271_R1_H3_R1
