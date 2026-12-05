import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R1_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R2.H1.R3.H2.R3.H4.R1.H2.R1.H1
-- Credit: @dogaozden

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R1_H2_R1.H1 := by
  intro S T hT
  classical
  calc T.card ≤ ((Finset.univ : Finset (S × S)).image (fun x => line[ℝ, (x.1 : EuclideanSpace ℝ (Fin 2)), (x.2 : EuclideanSpace ℝ (Fin 2))])).card :=
        Finset.card_le_card_of_injOn (fun t => line[ℝ, (t.1 : EuclideanSpace ℝ (Fin 2)), (t.2.1 : EuclideanSpace ℝ (Fin 2))])
          (by intro t _; exact Finset.mem_image.mpr ⟨(t.1, t.2.1), Finset.mem_univ _, rfl⟩) hT
    _ ≤ (Finset.univ : Finset (S × S)).card := Finset.card_image_le
    _ = S.card ^ 2 := by simp [Finset.card_univ, Fintype.card_prod, sq]
