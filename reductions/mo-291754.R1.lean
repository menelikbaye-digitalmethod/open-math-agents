import OMAStatements.S_mo_291754

namespace OMA.R_mo_291754_R1

open OMA.S_mo_291754

/-- The proposed least term has the sphere-point count property. -/
def H1 : Prop := (Real.sqrt 74) ∈ {r : ℝ | 0 ≤ r ∧ 100 ≤ (spherePoints r).ncard}

/-- Every term with the sphere-point count property is at least the proposed least term. -/
def H2 : Prop := ∀ x ∈ {r : ℝ | 0 ≤ r ∧ 100 ≤ (spherePoints r).ncard}, (Real.sqrt 74) ≤ x

theorem main : H1 → H2 → type_of% @OMA.S_mo_291754.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_291754_R1
