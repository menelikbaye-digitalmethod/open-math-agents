import OMAStatements.S_oeis_a377142

namespace OMA.R_oeis_a377142_R1

open OMA.S_oeis_a377142

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ m : ℕ, T m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p ^ (q - 1))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (Set.Infinite {m : ℕ | T m})

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a377142.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a377142_R1
