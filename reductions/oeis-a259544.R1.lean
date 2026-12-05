import OMAStatements.S_oeis_a259544

namespace OMA.R_oeis_a259544_R1

open OMA.S_oeis_a259544
open scoped BigOperators

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (a 4 = 7 ∧ ∀ n : ℕ, 0 < n → (a n < 2 ^ (n - 1) ↔ n = 4))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (2 : ℝ) ^ n) Filter.atTop Filter.atTop)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a259544.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a259544_R1
