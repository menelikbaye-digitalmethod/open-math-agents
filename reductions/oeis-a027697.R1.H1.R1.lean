import OMAReductions.R_oeis_a027697_R1

namespace OMA.R_oeis_a027697_R1_H1_R1

open Filter OMA.S_oeis_a027697

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  ({p : ℕ | p.Prime ∧ Odd (s2 p)}.Infinite)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ({p : ℕ | p.Prime ∧ Even (s2 p)}.Infinite)

theorem main : H1 → H2 → OMA.R_oeis_a027697_R1.H1 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a027697_R1_H1_R1
