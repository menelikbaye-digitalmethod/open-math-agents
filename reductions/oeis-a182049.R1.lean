import OMAStatements.S_oeis_a182049

namespace OMA.R_oeis_a182049_R1

open OMA.S_oeis_a182049

/-- The factorial of `41` does not contain every decimal digit. -/
def H1 : Prop :=
  41 ∈ {m : ℕ | ¬ ∀ d < 10, d ∈ Nat.digits 10 (Nat.factorial m)}

/-- Every `m` whose factorial omits a decimal digit is at most `41`. -/
def H2 : Prop :=
  ∀ m ∈ {m : ℕ | ¬ ∀ d < 10, d ∈ Nat.digits 10 (Nat.factorial m)}, m ≤ 41

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a182049.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a182049_R1
