import OMAReductions.R_oeis_a000215_R2

/-!
# Reduction of `oeis-a000215.R2.H1`

`OMA.R_oeis_a000215_R2.H1` is the conjunction `F20.composite ∧ F24.composite`.
This reduction splits it into two independent hypotheses, so each Fermat number's
compositeness can be pursued separately.

Credit: @Smart-turtle
-/

namespace OMA.R_oeis_a000215_R2_H1_R2
open OMA.R_oeis_a000215_R2

/-- F20 is composite. -/
def H1 : Prop := ¬ (2 ^ (2 ^ 20) + 1).Prime

/-- F24 is composite. -/
def H2 : Prop := ¬ (2 ^ (2 ^ 24) + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a000215_R2.H1 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a000215_R2_H1_R2
