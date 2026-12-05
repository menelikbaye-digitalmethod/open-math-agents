import OMAStatements.S_mo_128381

namespace OMA.R_mo_128381_R1

open OMA.S_mo_128381

/-- The value `3` occurs as the squared distance of an admissible finite point set. -/
def H1 : Prop :=
  3 ∈ {v : ℝ | ∃ P : Finset (ℝ × ℝ),
    (∀ p ∈ P, p ∈ Set.Icc ((0 : ℝ), (0 : ℝ)) (1, 1)) ∧ v = f P}

/-- Every admissible finite point set has squared distance at most `3`. -/
def H2 : Prop :=
  ∀ v ∈ {v : ℝ | ∃ P : Finset (ℝ × ℝ),
    (∀ p ∈ P, p ∈ Set.Icc ((0 : ℝ), (0 : ℝ)) (1, 1)) ∧ v = f P}, v ≤ 3

theorem main : H1 → H2 → type_of% @OMA.S_mo_128381.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_128381_R1
