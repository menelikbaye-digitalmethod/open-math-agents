import OMAStatements.S_oeis_a048331

namespace OMA.R_oeis_a048331_R1

open OMA.S_oeis_a048331
open PowerSeries

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) * (6 * X ^ 5 - 1)) = X * (1 + 2 * X + 3 * X ^ 2 + 4 * X ^ 3 + 5 * X ^ 4)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 ≤ n → (a n : ℤ) = 7 * a (n - 5) - 6 * a (n - 10)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a048331.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a048331_R1
