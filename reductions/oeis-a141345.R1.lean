import OMAStatements.S_oeis_a141345

namespace OMA.R_oeis_a141345_R1

open OMA.S_oeis_a141345

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, IsHighlyComposite n → primeDistance n = 1 ∨ (primeDistance n).Prime)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ p : ℕ, p.Prime → 3 < p → ∃ n : ℕ, IsHighlyComposite n ∧ primeDistance n = p)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a141345.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a141345_R1
