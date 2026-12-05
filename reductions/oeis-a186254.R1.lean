import OMAStatements.S_oeis_a186254

namespace OMA.R_oeis_a186254_R1

open OMA.S_oeis_a186254

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, ∀ n : ℕ, K < n → u m n = 0 → (m * n + m - 1).Prime)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ n : ℕ, 1 ≤ n → u 2 n = 0 → (2 * n + 1).Prime)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a186254.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a186254_R1
