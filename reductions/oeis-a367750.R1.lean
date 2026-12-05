import OMAStatements.S_oeis_a367750

namespace OMA.R_oeis_a367750_R1

open OMA.S_oeis_a367750

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → a n = a m → n = m)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ a n = k)

/-- Component 3 of the original conjunction. -/
def H3 : Prop :=
  (∀ n m : ℕ, 1 ≤ n → n < m → (a n).Prime → (a m).Prime → a n < a m)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a367750.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a367750_R1
