import OMAStatements.S_oeis_a338059

namespace OMA.R_oeis_a338059_R1

open OMA.S_oeis_a338059

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → a n = a m → n = m)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ v : ℕ, 1 ≤ v → ∃ n : ℕ, 1 ≤ n ∧ a n = v)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338059.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a338059_R1
