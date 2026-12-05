import OMAStatements.S_oeis_a306334

namespace OMA.R_oeis_a306334_R1

open OMA.S_oeis_a306334

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, 10 ≤ n → (a n : ℤ) = 2 * a (n - 1) + 3 * a (n - 2) - 5 * a (n - 3) - a (n - 4) - 2 * a (n - 6) + 3 * a (n - 7) + a (n - 8) - a (n - 9))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) + 1) * ((1 - 2 * PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3) * (1 - 2 * PowerSeries.X ^ 2 - PowerSeries.X ^ 4 + PowerSeries.X ^ 6)) = 1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 - PowerSeries.X ^ 4 + 2 * PowerSeries.X ^ 5 + PowerSeries.X ^ 6 - PowerSeries.X ^ 7

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306334.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a306334_R1
