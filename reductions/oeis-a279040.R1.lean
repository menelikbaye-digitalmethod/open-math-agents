import OMAStatements.S_oeis_a279040

namespace OMA.R_oeis_a279040_R1

open OMA.S_oeis_a279040

/-- The finite computation exhibiting the maximal term. -/
def H1 : Prop := T 503222

/-- The unbounded maximality assertion. -/
def H2 : Prop := ∀ m : ℕ, T m → m ≤ 503222

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a279040.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a279040_R1
