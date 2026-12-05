import OMAStatements.S_oeis_a312926

namespace OMA.R_oeis_a312926_R1

open OMA.S_oeis_a312926
open PowerSeries

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, 10 < n → a n = 2 * a (n - 1) - a (n - 2) - a (n - 4) + 2 * a (n - 5) - a (n - 6) - a (n - 8) + 2 * a (n - 9) - a (n - 10))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  mk a * ((X^8 + X^4 + 1)*(X - 1)^2 : PowerSeries ℤ) = X^10 + 2*X^9 + 2*X^8 - X^7 + 2*X^6 + X^5 + 2*X^4 - X^3 + 2*X^2 + 2*X + 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a312926.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a312926_R1
