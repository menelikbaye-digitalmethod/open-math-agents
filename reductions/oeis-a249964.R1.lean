import OMAStatements.S_oeis_a249964

namespace OMA.R_oeis_a249964_R1

open OMA.S_oeis_a249964
open PowerSeries

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  PowerSeries.mk (fun k => (a (k + 1) : ℚ)) * (1 - X) ^ 10 = 15 + 1443 * X + 22329 * X ^ 2 + 96055 * X ^ 3 + 145209 * X ^ 4 + 81921 * X ^ 5 + 15359 * X ^ 6 + 549 * X ^ 7

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 < n → (a n : ℤ) = 10 * a (n - 1) - 45 * a (n - 2) + 120 * a (n - 3) - 210 * a (n - 4) + 252 * a (n - 5) - 210 * a (n - 6) + 120 * a (n - 7) - 45 * a (n - 8) + 10 * a (n - 9) - a (n - 10)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a249964.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a249964_R1
