import OMAStatements.S_oeis_a268928

namespace OMA.R_oeis_a268928_R1

open OMA.S_oeis_a268928

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  AlmostAlways (fun n => (a n : ℝ) < 2 * Real.log (e n) ^ 2)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  AlmostAlways (fun n => 2 * (n : ℝ) ^ 2 / 6 < a n ∧ (a n : ℝ) < 2 * (n : ℝ) ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a268928.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a268928_R1
