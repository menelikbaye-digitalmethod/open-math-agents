import OMAStatements.S_oeis_a250155

namespace OMA.R_oeis_a250155_R1

open OMA.S_oeis_a250155
open PowerSeries

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * ((1 - X) ^ 7 : PowerSeries ℚ) = X * (107 + 703 * X + 1243 * X ^ 2 + 432 * X ^ 3 + 41 * X ^ 4 - 7 * X ^ 5 + X ^ 6))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ n : ℕ, 8 ≤ n → (a n : ℚ) = 7 * a (n - 1) - 21 * a (n - 2) + 35 * a (n - 3) - 35 * a (n - 4) + 21 * a (n - 5) - 7 * a (n - 6) + a (n - 7))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a250155.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a250155_R1
