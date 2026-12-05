import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro S F G H T h t ht
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h t ht
  exact ⟨fun e => h4 (by rw [e]), fun e => h5 (by rw [e]), fun e => h6 (by rw [e]), h1, h2, h3⟩
