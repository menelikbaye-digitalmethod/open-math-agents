import OMAStatements.S_oeis_a310618

namespace OMA.R_oeis_a310618_R1

open OMA.S_oeis_a310618
open PowerSeries

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 10 - 2 * X ^ 5 + 1) = -2 * X ^ 11 + 3 * X ^ 10 + 4 * X ^ 9 + 8 * X ^ 8 + 14 * X ^ 7 + 20 * X ^ 6 + 16 * X ^ 5 + 16 * X ^ 4 + 14 * X ^ 3 + 6 * X ^ 2 + 4 * X + 1

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ n : ℕ, 11 < n → (a n : ℤ) = 2 * a (n - 5) - a (n - 10)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a310618.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a310618_R1
