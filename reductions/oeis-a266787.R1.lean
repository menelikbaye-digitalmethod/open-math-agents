import OMAStatements.S_oeis_a266787

namespace OMA.R_oeis_a266787_R1

open OMA.S_oeis_a266787
open PowerSeries

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, 10 < n → (a n : ℤ) = 11001 * a (n - 2) - 10011000 * a (n - 4) + 10000000 * a (n - 6))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  PowerSeries.mk (fun n => (a n : ℚ)) = (1 + 11 * X - 9901 * X ^ 2 + 889100 * X ^ 3 - 979100 * X ^ 4 + 7891000 * X ^ 5 - 109001000 * X ^ 6 + 1090110000 * X ^ 7 + 9990000 * X ^ 8 - 1100000000 * X ^ 9 + 100000000 * X ^ 10) * ((1 - X) * (1 + X) * (1 - 100 * X) * (1 + 100 * X) * (1 - 1000 * X ^ 2))⁻¹

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a266787.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a266787_R1
