import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2_H3_R3
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H1.R3.H2

Credit: @DPS0340
-/

namespace Proof101Rescue49929H2

theorem h2 : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2_H3_R3.H2 := by
  intro U V
  exact Finset.card_product U V

end Proof101Rescue49929H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2_H3_R3.H2 :=
  Proof101Rescue49929H2.h2
