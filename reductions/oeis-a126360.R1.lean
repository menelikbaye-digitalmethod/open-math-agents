import OMAStatements.S_oeis_a126360

namespace OMA.R_oeis_a126360_R1

open OMA.S_oeis_a126360
open Finset Matrix PowerSeries

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, 3 < n → a n = 4 * a (n - 1) - 3 * a (n - 2) - a (n - 3))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  denominator * generating = numerator

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a126360.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a126360_R1
