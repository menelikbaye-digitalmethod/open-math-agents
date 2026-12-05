import OMAReductions.R_oeis_a279144_R1_H2_R2

/-!
# Reduction oeis-a279144.R1.H2.R2.H2.R1: base generation vs later generations
on the transverse even-parity condition

The parent asks that the three transverse neighbors of `(7, 1)` have even
parity for every generation `t ≥ 12`. That family splits into the base
generation `t = 12` (H1) and the later generations `t ≥ 13` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a279144_R1_H2_R2_H2_R1

open OMA.S_oeis_a279144

/-- The three transverse neighbors of `(7, 1)` have even parity at generation 12. -/
def H1 : Prop :=
  (cell 137 12 6 1 ^^ cell 137 12 8 1 ^^ cell 137 12 7 2) = false

/-- The three transverse neighbors of `(7, 1)` have even parity for every
    generation `t ≥ 13`. -/
def H2 : Prop :=
  ∀ t : ℕ, 13 ≤ t →
    (cell 137 t 6 1 ^^ cell 137 t 8 1 ^^ cell 137 t 7 2) = false

theorem main : H1 → H2 → OMA.R_oeis_a279144_R1_H2_R2.H2 := by
  intro h12 hge t ht
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact h12
  · have : 13 ≤ t := by omega
    exact hge t this

end OMA.R_oeis_a279144_R1_H2_R2_H2_R1
