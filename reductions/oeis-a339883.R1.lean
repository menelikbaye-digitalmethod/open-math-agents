import OMAStatements.S_oeis_a339883

namespace OMA.R_oeis_a339883_R1

open OMA.S_oeis_a339883

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ x : ℕ, IsStart x → Nat.totient (x + 24) ≠ Nat.totient x)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ x : ℕ, IsStart x → 24 ∣ Nat.totient x)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a339883.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a339883_R1
