import OMAStatements.S_oeis_a269657

namespace OMA.R_oeis_a269657_R1

open OMA.S_oeis_a269657
open PowerSeries

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  mk (fun n => (a n : ℤ)) * (1 - X) ^ 5 = (1 + 10 * X + 14 * X ^ 2 - 2 * X ^ 3 + X ^ 4 : PowerSeries ℤ)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ n : ℕ, 5 < n → (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a269657.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a269657_R1
