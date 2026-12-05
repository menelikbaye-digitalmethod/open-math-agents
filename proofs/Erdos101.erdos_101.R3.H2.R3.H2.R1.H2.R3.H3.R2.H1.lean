import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R3_H3_R2
import Mathlib
namespace OMAProof86476H1
open EuclideanGeometry
open scoped Classical
theorem main : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R3_H3_R2.H1 := by
  intro W1 W2 W3 h12 h13 h23
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
    Finset.card_union_of_disjoint h12]

end OMAProof86476H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R3_H3_R2.H1 := OMAProof86476H1.main
