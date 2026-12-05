import OMAStatements.S_oeis_a375215

namespace OMA.R_oeis_a375215_R1

open OMA.S_oeis_a375215

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → (solutions n).Nonempty → ∃ k : ℕ, n = 2 ^ k)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ k : ℕ, (solutions (2 ^ k)).Infinite)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a375215.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a375215_R1
