import OMAStatements.S_oeis_a400802

namespace OMA.R_oeis_a400802_R1

open OMA.S_oeis_a400802

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, 2 ≤ n → Even n → a n = Nat.totient n - 1 + (if 5 ∣ n then 1 else 0))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ n : ℕ, 11 ≤ n → Odd n → a n = 2 * Nat.totient n + 3 + 2 * (if 5 ∣ n then 1 else 0))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a400802.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a400802_R1
