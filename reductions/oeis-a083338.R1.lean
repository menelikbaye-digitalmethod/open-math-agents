import OMAStatements.S_oeis_a083338

namespace OMA.R_oeis_a083338_R1

open OMA.S_oeis_a083338

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, Even n → 4 ≤ n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ n : ℕ, Odd n → 7 ≤ n → ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a083338.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a083338_R1
