import OMAStatements.S_mo_295705

namespace OMA.R_mo_295705_R1

open OMA.S_mo_295705

/-- The constant `1/4` is positive and admissible. -/
def H1 : Prop := (1 / 4 : ℝ) ∈ {c : ℝ | 0 < c ∧ Admissible c}

/-- Every positive admissible constant is at most `1/4`. -/
def H2 : Prop := ∀ c ∈ {c : ℝ | 0 < c ∧ Admissible c}, c ≤ (1 / 4 : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_mo_295705.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_295705_R1
