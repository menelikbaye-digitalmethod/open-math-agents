import OMAStatements.S_oeis_a175019

namespace OMA.R_oeis_a175019_R1

open OMA.S_oeis_a175019

/-- Every position set is nonempty. -/
def H1 : Prop := ∀ n : ℕ, (positions n).Nonempty

/-- Every position set has the displayed cardinality. -/
def H2 : Prop := ∀ n : ℕ, (positions n).encard = ((2 * n + 2 : ℕ) : ENat)

/-- The greatest position has the displayed value. -/
def H3 : Prop := ∀ n : ℕ, IsGreatest (positions n) ((n + 3) ^ 2 - 8)

/-- The least positive-index position has the displayed value. -/
def H4 : Prop := ∀ n : ℕ, 0 < n → IsLeast (positions n) ((n - 1) ^ 2 + 2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a175019.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a175019_R1
