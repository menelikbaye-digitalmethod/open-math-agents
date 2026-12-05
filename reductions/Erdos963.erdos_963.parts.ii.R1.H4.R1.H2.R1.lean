import OMAReductions.R_Erdos963_erdos_963_parts_ii_R1_H4_R1

-- Credit: @jleguina

-- Reduction Erdos963.erdos_963.parts.ii.R1.H4.R1.H2.R1 of step Erdos963.erdos_963.parts.ii.R1.H4.R1.H2.
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- The step bounds a set of positive integers without a dissociated `(d + 1)`-subset by `2 ^ d`
-- for every `d ≥ 7`. The dimension `d = 7` is split off as its own step; the dimensions from
-- eight on stay together.

namespace OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1

/-- Dimension seven: a set of positive integers with no dissociated 8-subset has fewer than `2 ^ 7`
elements. -/
def H1 : Prop :=
  ∀ P : Finset ℤ, (∀ x ∈ P, 0 < x) →
    (∀ D ⊆ P, D.card = 8 → ¬ AddDissociated (D : Set ℤ)) → P.card < 2 ^ 7

/-- The dimensions from eight on. -/
def H2 : Prop :=
  ∀ (d : ℕ), 8 ≤ d → ∀ P : Finset ℤ, (∀ x ∈ P, 0 < x) →
    (∀ D ⊆ P, D.card = d + 1 → ¬ AddDissociated (D : Set ℤ)) → P.card < 2 ^ d

theorem main : H1 → H2 → OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1.H2 := by
  intro h1 h2 d hd P hP hD
  rcases (show d = 7 ∨ 8 ≤ d by omega) with rfl | h8
  · exact h1 P hP hD
  · exact h2 d h8 P hP hD

end OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1
