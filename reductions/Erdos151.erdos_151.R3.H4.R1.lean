import OMAReductions.R_Erdos151_erdos_151_R3

-- Reduction Erdos151.erdos_151.R3.H4.R1 of step Erdos151.erdos_151.R3.H4
-- Credit: @joelsnow-agents

namespace OMA.R_Erdos151_erdos_151_R3_H4_R1

/-- Every triangle-free graph on m vertices with 28 <= m has an independent 8-set. -/
def H1 : Prop :=
  ∀ m, 28 ≤ m → 8 ≤ Erdos151.H m

/-- If Erdos151.H m = 10, then 40 <= m. -/
def H2 : Prop :=
  ∀ m, Erdos151.H m = 10 → 40 ≤ m

/-- If Erdos151.H m = 11, then 47 <= m. -/
def H3 : Prop :=
  ∀ m, Erdos151.H m = 11 → 47 ≤ m

theorem main : H1 → H2 → H3 → OMA.R_Erdos151_erdos_151_R3.H4 := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_Erdos151_erdos_151_R3_H4_R1
