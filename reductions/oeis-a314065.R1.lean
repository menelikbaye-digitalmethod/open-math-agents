import OMAStatements.S_oeis_a314065

namespace OMA.R_oeis_a314065_R1

open OMA.S_oeis_a314065
open PowerSeries

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 12 - X ^ 7 - X ^ 5 + 1) = X ^ 12 + 5 * X ^ 11 + 11 * X ^ 10 + 15 * X ^ 9 + 22 * X ^ 8 + 25 * X ^ 7 + 26 * X ^ 6 + 25 * X ^ 5 + 22 * X ^ 4 + 15 * X ^ 3 + 11 * X ^ 2 + 5 * X + 1

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ n : ℕ, 12 < n → (a n : ℤ) = a (n - 5) + a (n - 7) - a (n - 12)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a314065.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a314065_R1
