import OMAStatements.S_oeis_a402157

namespace OMA.R_oeis_a402157_R1

open OMA.S_oeis_a402157

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ M : ℝ, Filter.Tendsto (ratio {k | M < (A034694 k : ℝ) / A061026 k}) Filter.atTop (nhds 1))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (Filter.Tendsto (ratio S) Filter.atTop (nhds 1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a402157.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a402157_R1
