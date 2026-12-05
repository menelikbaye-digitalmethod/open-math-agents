import OMAStatements.S_oeis_a311674

namespace OMA.R_oeis_a311674_R1

open OMA.S_oeis_a311674
open PowerSeries

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 2 - X + 1) * (X ^ 2 + X + 1) ^ 2 * (X ^ 6 + X ^ 3 + 1)) = -X ^ 16 + 2 * X ^ 14 + 2 * X ^ 13 + 6 * X ^ 12 + 7 * X ^ 11 + 10 * X ^ 10 + 15 * X ^ 9 + 8 * X ^ 8 + 21 * X ^ 7 + 8 * X ^ 6 + 16 * X ^ 5 + 7 * X ^ 4 + 8 * X ^ 3 + 5 * X ^ 2 + 3 * X + 1

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ n : ℕ, 16 < n → (a n : ℤ) = a (n - 1) - a (n - 2) + a (n - 3) - a (n - 4) + a (n - 5) + a (n - 9) - a (n - 10) + a (n - 11) - a (n - 12) + a (n - 13) - a (n - 14)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a311674.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a311674_R1
