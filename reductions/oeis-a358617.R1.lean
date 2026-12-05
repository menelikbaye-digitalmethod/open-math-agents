import OMAStatements.S_oeis_a358617

namespace OMA.R_oeis_a358617_R1

open OMA.S_oeis_a358617

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  ((2 / 5 : ℝ) < Filter.liminf (fun n : ℕ => (a n : ℝ) / n) Filter.atTop)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (Filter.limsup (fun n : ℕ => (a n : ℝ) / n) Filter.atTop < (3 / 5 : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a358617.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a358617_R1
