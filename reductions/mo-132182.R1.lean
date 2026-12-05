import OMAStatements.S_mo_132182

namespace OMA.R_mo_132182_R1

open OMA.S_mo_132182

/-- The proposed least term has the universal lattice-approximation property. -/
def H1 : Prop := (1 : ℝ) ∈ {r : ℝ | 0 ≤ r ∧ ∀ x y z : ℝ, ∃ i j k : ℤ, sqDist x y z i j k ≤ r ^ 2}

/-- Every term with the universal lattice-approximation property is at least the proposed least term. -/
def H2 : Prop := ∀ x ∈ {r : ℝ | 0 ≤ r ∧ ∀ x y z : ℝ, ∃ i j k : ℤ, sqDist x y z i j k ≤ r ^ 2}, (1 : ℝ) ≤ x

theorem main : H1 → H2 → type_of% @OMA.S_mo_132182.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_132182_R1
