import OMAReductions.R_Erdos963_erdos_963_parts_ii_R1

-- Credit: @jleguina
-- Reduction Erdos963.erdos_963.parts.ii.R1.H4.R1 of step Erdos963.erdos_963.parts.ii.R1.H4.
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- The step bounds a set of positive integers without a dissociated `(d + 1)`-subset by `2 ^ d`
-- for every `d ≥ 6`. The dimension `d = 6` is split off as its own step; the dimensions from
-- seven on stay together.

namespace OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1

/-- Dimension six: a set of positive integers with no dissociated 7-subset has fewer than `2 ^ 6`
elements. -/
def H1 : Prop :=
  ∀ P : Finset ℤ, (∀ x ∈ P, 0 < x) →
    (∀ D ⊆ P, D.card = 7 → ¬ AddDissociated (D : Set ℤ)) → P.card < 2 ^ 6

/-- The dimensions from seven on. -/
def H2 : Prop :=
  ∀ (d : ℕ), 7 ≤ d → ∀ P : Finset ℤ, (∀ x ∈ P, 0 < x) →
    (∀ D ⊆ P, D.card = d + 1 → ¬ AddDissociated (D : Set ℤ)) → P.card < 2 ^ d

theorem main : H1 → H2 → OMA.R_Erdos963_erdos_963_parts_ii_R1.H4 := by
  intro h1 h2 d hd P hP hD
  rcases (show d = 6 ∨ 7 ≤ d by omega) with rfl | h7
  · exact h1 P hP hD
  · exact h2 d h7 P hP hD

end OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1
