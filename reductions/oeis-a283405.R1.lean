import OMAStatements.S_oeis_a283405

namespace OMA.R_oeis_a283405_R1

open OMA.S_oeis_a283405
open PowerSeries

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, 34 ≤ n → (a n : ℚ) = 10 * a (n - 1) + a (n - 2) - 10 * a (n - 3))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) * (X + 1) * (10 * X - 1) : PowerSeries ℚ) = -11000000000000000000000000000000 * X ^ 33 + 100000000000000000000000000000 * X ^ 32 + 11000000000000000000000000000000 * X ^ 31 - 100000000000000000000000000000 * X ^ 30 + 88900000000 * X ^ 13 + 1010000000 * X ^ 12 - 89990000000 * X ^ 11 - 1000000000 * X ^ 10 + 1090000000 * X ^ 9 - 10000000 * X ^ 8 + 100000 * X ^ 7 - 90000 * X ^ 5 - 1000 * X ^ 4 + 1100 * X ^ 3 - 10 * X ^ 2 - 9 * X + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a283405.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a283405_R1
