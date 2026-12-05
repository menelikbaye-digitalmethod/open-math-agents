import OMAStatements.S_oeis_a264797

namespace OMA.R_oeis_a264797_R1

open OMA.S_oeis_a264797
open PowerSeries

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, 8 ≤ n → (a n : ℚ) = 2 * a (n - 2) - 2 * a (n - 6) + a (n - 8))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) ^ 3 * (1 + X) ^ 3 * (1 + X ^ 2) : PowerSeries ℚ) = 1 + 5 * X + 6 * X ^ 2 + 14 * X ^ 3 + X ^ 4 + 5 * X ^ 5)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a264797.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a264797_R1
