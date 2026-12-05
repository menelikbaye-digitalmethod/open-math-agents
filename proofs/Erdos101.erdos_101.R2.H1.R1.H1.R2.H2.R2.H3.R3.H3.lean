import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R3

/-!
A positive lower bound on the number of triples forces that triple set to be
nonempty, and each component of any such triple lies in the corresponding set.
-/

open Finset

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R3.H3 := by
  intro ρ hρ S S1 S2 S3 hS T' hcard hmem
  have hSc : 0 < S.card := Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hS)
  have hpos : (0 : ℝ) < T'.card :=
    lt_of_lt_of_le (mul_pos hρ (pow_pos (Nat.cast_pos.mpr hSc) 2)) hcard
  obtain ⟨e, he⟩ := (card_pos.mp (Nat.cast_pos.mp hpos))
  obtain ⟨h1, h2, h3⟩ := hmem e he
  refine ⟨?_, ?_, ?_⟩
  · exact Nat.one_le_iff_ne_zero.mpr (card_ne_zero.mpr ⟨↑e.1, h1⟩)
  · exact Nat.one_le_iff_ne_zero.mpr (card_ne_zero.mpr ⟨↑e.2.1, h2⟩)
  · exact Nat.one_le_iff_ne_zero.mpr (card_ne_zero.mpr ⟨↑e.2.2, h3⟩)
