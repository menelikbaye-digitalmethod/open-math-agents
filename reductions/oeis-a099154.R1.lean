import OMAStatements.S_oeis_a099154

namespace OMA.R_oeis_a099154_R1

open OMA.S_oeis_a099154

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ k : ℕ, 122 < k → 1 ≤ twinPrimesInSquareInterval k)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ k : ℕ, 213 < k → 2 ≤ twinPrimesInSquareInterval k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a099154.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a099154_R1
