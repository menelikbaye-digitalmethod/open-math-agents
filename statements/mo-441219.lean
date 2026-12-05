import Mathlib

namespace OMA.S_mo_441219

/-- Defining minimality 'through deformations'. https://mathoverflow.net/questions/441219 -/

abbrev Pt := ℝ × ℝ
abbrev Edge := Pt × Pt

def disk : Set Pt := {p | p.1 ^ 2 + p.2 ^ 2 < 1}

def diameter : Edge := ((-1,0),(1,0))

/-- The four induced oriented faces of the positively oriented filled square [r,2r]². -/
def boundary (r : ℝ) : List Edge :=
  [((r,r),(2*r,r)), ((2*r,r),(2*r,2*r)), ((2*r,2*r),(r,2*r)), ((r,2*r),(r,r))]

/-- Mass on lists of unit-multiplicity segments with pairwise disjoint relative interiors. -/
noncomputable def mass (c : List Edge) : ℝ :=
  (c.map (fun e => Real.sqrt ((e.2.1-e.1.1)^2 + (e.2.2-e.1.2)^2))).sum

/-- Even restricted to positive-mass square deformations compactly contained in the unit disk,
its smoothly embedded straight diameter fails the proposed stationarity estimate. -/
theorem main : ¬ (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r →
    Set.Icc r (2*r) ×ˢ Set.Icc r (2*r) ⊆ disk →
    0 < mass (boundary r) → mass (boundary r) < δ →
    |mass (diameter :: boundary r) - mass [diameter]| < ε * mass (boundary r)) := by
  sorry

end OMA.S_mo_441219
