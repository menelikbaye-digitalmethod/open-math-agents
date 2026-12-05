import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R3_H2_R1

-- Step Erdos101.erdos_101.R1.H2.R3.H2.R2.H4.R3.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R3.H2.R2.H4.R3.H2.R1
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R3_H2_R1_H1

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R3_H2_R1.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R3_H2_R1.H1
  intro X Y B hB
  calc B.card ≤ ((X ×ˢ Y).image (fun z => line[ℝ, z.1, z.2])).card := by
        apply Finset.card_le_card
        intro L hL
        obtain ⟨x, hx, y, hy, h⟩ := hB L hL
        exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, by first | exact h | exact h.symm⟩
    _ ≤ (X ×ˢ Y).card := Finset.card_image_le
    _ = X.card * Y.card := Finset.card_product _ _

end ODStep_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R3_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R3_H2_R1.H1 := ODStep_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R3_H2_R1_H1.leaf
