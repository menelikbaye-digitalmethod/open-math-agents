import OMAStatements.S_oeis_a394263

namespace OMA.R_oeis_a394263_R1

open OMA.S_oeis_a394263

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 1 ≤ k ∧ dist2 k < ε)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ k : ℕ, 1 ≤ k → dist2 k ≠ 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a394263.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a394263_R1
