import OMAStatements.S_oeis_a223204

namespace OMA.R_oeis_a223204_R1

open OMA.S_oeis_a223204
open PowerSeries Finset

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - 9 * X + 2 * X ^ 2) = 3 * X * (3 - 2 * X)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (a n : ℝ) = (3 * 2 ^ (-1 - (n : ℤ)) * ((9 - Real.sqrt 73) ^ n * (3 + Real.sqrt 73) + (-3 + Real.sqrt 73) * (9 + Real.sqrt 73) ^ n)) / Real.sqrt 73

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a223204.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a223204_R1
