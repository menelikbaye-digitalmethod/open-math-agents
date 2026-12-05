import OMAStatements.S_oeis_a399907

namespace OMA.R_oeis_a399907_R1

open OMA.S_oeis_a399907

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, 2 ≤ n → ∃! m : ℕ, 0 < m ∧ ∀ k : ℕ, row n k ≠ m)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ n : ℕ, 4 ≤ n → (a n : ℤ) = (A399908 n : ℤ) - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399907.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a399907_R1
