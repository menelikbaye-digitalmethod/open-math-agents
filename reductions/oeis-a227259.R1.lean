import OMAStatements.S_oeis_a227259

namespace OMA.R_oeis_a227259_R1

open OMA.S_oeis_a227259

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → arrayCount n = ternaryCount n)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  generatingSeries = (PowerSeries.X * (3 - 6*PowerSeries.X + 8*PowerSeries.X^2 - 5*PowerSeries.X^3 + PowerSeries.X^4)) * ((1 - PowerSeries.X)^5)⁻¹

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a227259.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a227259_R1
