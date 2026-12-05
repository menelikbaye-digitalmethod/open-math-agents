import OMAReductions.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H1_R1

-- Credit: @jleguina

-- Reduction Erdos963.erdos_963.parts.ii.R1.H4.R1.H2.R1.H1.R1.H2.R1 of step Erdos963.erdos_963.parts.ii.R1.H4.R1.H2.R1.H1.R1.H2.
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- The step bounds a set of positive integers without a dissociated 7-subset by 2 ^ 6, the
-- statement of step Erdos963.erdos_963.parts.ii.R1.H4.R1.H1. The split is the one of
-- Erdos963.erdos_963.parts.ii.R1.H4.R1.H1.R1: H1 bounds integers congruent to 1 mod 4 without a
-- dissociated 7-subset by 32, H2 is the dimension five, and main is the instance d = 5 of the
-- general step pas_step of the parent reduction.

namespace OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H1_R1_H2_R1

/-- Integers congruent to 1 mod 4 without a dissociated 7-subset number at most 32. -/
def H1 : Prop :=
  ∀ W : Finset ℤ, (∀ w ∈ W, w % 4 = 1) →
    (∀ D ⊆ W, D.card = 7 → ¬ AddDissociated (D : Set ℤ)) → W.card ≤ 32

/-- Dimension five: a set of positive integers without a dissociated 6-subset has fewer than
`2 ^ 5` elements. -/
def H2 : Prop :=
  ∀ P : Finset ℤ, (∀ x ∈ P, 0 < x) →
    (∀ D ⊆ P, D.card = 6 → ¬ AddDissociated (D : Set ℤ)) → P.card < 2 ^ 5

theorem main : H1 → H2 → OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H1_R1.H2 :=
  fun hw hd => OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H1_R1.pas_step 5 hw hd

end OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H1_R1_H2_R1
