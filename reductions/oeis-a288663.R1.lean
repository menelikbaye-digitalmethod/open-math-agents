import OMAStatements.S_oeis_a288663

namespace OMA.R_oeis_a288663_R1

open OMA.S_oeis_a288663
open PowerSeries

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 2 * X ^ 2) : PowerSeries ℚ) = 1 + 2 * X - 6 * X ^ 2 - 2 * X ^ 3 + 10 * X ^ 4 - 8 * X ^ 6)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ n : ℕ, 7 ≤ n → (a n : ℚ) = 7 * a (n - 2) - 14 * a (n - 4) + 8 * a (n - 6))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a288663.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a288663_R1
