import OMAStatements.S_oeis_a113547

namespace OMA.R_oeis_a113547_R1

open OMA.S_oeis_a113547

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, 3 ≤ n → T n 3 = A007689 (n - 3))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ n : ℕ, 4 ≤ n → T n 4 = 2 ^ (n - 4) + 3 ^ (n - 3) + 4 ^ (n - 4))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a113547.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a113547_R1
