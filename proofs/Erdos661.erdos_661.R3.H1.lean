import OMAReductions.R_Erdos661_erdos_661_R3
import Mathlib

-- Step Erdos661.erdos_661.R3.H1: every squared distance between lattice points is a sum of two
-- squares, so (Fermat, Nat.eq_sq_add_sq_iff) the set of squared distances injects into the
-- admissible residues below R.
-- Credit: @faddat

open Classical in
theorem OMA.solution : OMA.R_Erdos661_erdos_661_R3.H1 := by
  intro A B q R C
  dsimp only
  intro h
  apply Finset.card_le_card
  intro t ht
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨hR, hC⟩ := h p hp
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hC, ?_⟩
  exact Nat.eq_sq_add_sq_iff.mp ⟨_, _, rfl⟩
