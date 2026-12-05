import OMAStatements.S_oeis_a120122

namespace OMA.R_oeis_a120122_R1

open OMA.S_oeis_a120122

/-- `139968` is itself a positive digit-totient-product fixed point. -/
def H1 : Prop :=
  139968 ∈ {m : ℕ | 0 < m ∧ IsDigitTotientProductFixedPoint m}

/-- Every positive digit-totient-product fixed point is at most `139968`. -/
def H2 : Prop :=
  ∀ m ∈ {m : ℕ | 0 < m ∧ IsDigitTotientProductFixedPoint m}, m ≤ 139968

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a120122.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a120122_R1
