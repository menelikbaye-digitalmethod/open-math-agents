import OMAStatements.S_oeis_a338274

namespace OMA.R_oeis_a338274_R1

open OMA.S_oeis_a338274

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, 1353559 < n → 0 < a n)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ n : ℕ, 2 ≤ n → 2 ≤ a n → (∀ k : ℕ, 2 ≤ k → k < n → a k < a n) → 5 ∣ n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338274.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a338274_R1
