import OMAReductions.R_OeisA159829_conjecture2_R1
-- Step OeisA159829.conjecture2.R1.H1: hypothesis H1 of reduction OeisA159829.conjecture2.R1
-- Credit: @muhuuh
-- infinite_of_count adapted from our proof of Erdos291.erdos_291.parts.i.R2.H1 (@muhuuh)

theorem OMA.solution : OMA.R_OeisA159829_conjecture2_R1.H1 := by
  intro h k hk
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨N, hN⟩ := h k hk (hfin.toFinset.card + 1)
  have hle := Set.ncard_le_ncard (Set.inter_subset_left (t := Set.Iio N)) hfin
  rw [Set.ncard_eq_toFinset_card _ hfin] at hle
  omega
