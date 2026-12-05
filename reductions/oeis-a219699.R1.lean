import OMAStatements.S_oeis_a219699

namespace OMA.R_oeis_a219699_R1

open OMA.S_oeis_a219699
open PowerSeries Finset

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 5 = X * (3 - 10 * X + 18 * X ^ 2 - 20 * X ^ 3 + 15 * X ^ 4 - 5 * X ^ 5)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 < n → (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a219699.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a219699_R1
