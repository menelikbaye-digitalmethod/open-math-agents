import OMAStatements.S_oeis_a250897

namespace OMA.R_oeis_a250897_R1

open OMA.S_oeis_a250897
open PowerSeries

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * ((1 - X) ^ 3 * (1 - 2 * X) ^ 3 * (1 - 3 * X)) = X * (32095 - 296719 * X + 1108848 * X ^ 2 - 2144026 * X ^ 3 + 2239408 * X ^ 4 - 1181770 * X ^ 5 + 162292 * X ^ 6 + 174146 * X ^ 7 - 73990 * X ^ 8)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → (a n : ℚ) = -17515 / 4 + 4833 * (2 : ℚ) ^ ((n : ℤ) - 1) + 198025 * (3 : ℚ) ^ ((n : ℤ) - 3) / 4 + (23737 / 2 - 28323 * (2 : ℚ) ^ ((n : ℤ) - 5)) * n + (5071 + 53217 * (2 : ℚ) ^ ((n : ℤ) - 5)) * n ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a250897.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a250897_R1
