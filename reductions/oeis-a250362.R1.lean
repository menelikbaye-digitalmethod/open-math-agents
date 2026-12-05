import OMAStatements.S_oeis_a250362

namespace OMA.R_oeis_a250362_R1

open OMA.S_oeis_a250362
open PowerSeries

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  ((1 - X) ^ 5 * PowerSeries.mk (fun n => (a n : ℤ)) = X * (16 + X + 10 * X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4 + X ^ 5))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ n : ℕ, 6 < n → (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a250362.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a250362_R1
