import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1
import Mathlib

/-!
# Cardinality of Three Pairwise Disjoint Point Classes (`Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R2.H1.R1.H2.R1.H1`)
-/

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro W1 W2 W3 h12 h13 h23
  have h12_3 : Disjoint (W1 ∪ W2) W3 := Finset.disjoint_union_left.mpr ⟨h13, h23⟩
  rw [Finset.card_union_of_disjoint h12_3, Finset.card_union_of_disjoint h12]
