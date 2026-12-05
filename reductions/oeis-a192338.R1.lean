import OMAStatements.S_oeis_a192338

namespace OMA.R_oeis_a192338_R1

open OMA.S_oeis_a192338
open Polynomial

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, 4 < n → a n = 4 * a (n - 1) + a (n - 2) - 10 * a (n - 3) - 4 * a (n - 4))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else a n) = G

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a192338.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a192338_R1
