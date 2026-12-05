import OMAStatements.S_oeis_a109132

namespace OMA.R_oeis_a109132_R1

open OMA.S_oeis_a109132

/-- `77! + 1` is itself a factorial Chen prime. -/
def H1 : Prop :=
  Nat.factorial 77 + 1 ∈ {p : ℕ | IsFactorialChenPrime p}

/-- Every factorial Chen prime is at most `77! + 1`. -/
def H2 : Prop :=
  ∀ p ∈ {p : ℕ | IsFactorialChenPrime p}, p ≤ Nat.factorial 77 + 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a109132.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a109132_R1
