import OMAStatements.S_oeis_a380354

namespace OMA.R_oeis_a380354_R1

open OMA.S_oeis_a380354

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → a n ∈ ({1, 2, 4, 6, 8, 12, 16, 20, 18, 40, 72, 96, 64, 48, 42} : Finset ℕ))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ n : ℕ, 187 ≤ n → a n = 20 ∨ a n = 64)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a380354.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a380354_R1
