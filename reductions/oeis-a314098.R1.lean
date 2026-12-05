import OMAStatements.S_oeis_a314098

namespace OMA.R_oeis_a314098_R1

open OMA.S_oeis_a314098
open PowerSeries

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 2 + X + 1) * (X ^ 4 - X ^ 2 + 1)) = X ^ 8 + 4 * X ^ 7 + 5 * X ^ 6 - 5 * X ^ 4 + 5 * X ^ 2 + 4 * X + 1

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 < n → (a n : ℤ) = a (n - 1) + a (n - 2) - 2 * a (n - 4) + a (n - 6) + a (n - 7) - a (n - 8)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a314098.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a314098_R1
