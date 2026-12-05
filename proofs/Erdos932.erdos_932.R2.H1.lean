import OMAReductions.R_Erdos932_erdos_932_R2
import Mathlib

-- Step Erdos932.erdos_932.R2.H1: hypothesis H1 of reduction Erdos932.erdos_932.R2
-- Credit: @muhuuh
-- If the set S were finite, every S ∩ [0, N) would have at most #S elements, contradicting the
-- hypothesis at m = #S + 1.

theorem OMA.solution : OMA.R_Erdos932_erdos_932_R2.H1 := by
  intro h
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨N, hN⟩ := h (hfin.toFinset.card + 1)
  have hle := Set.ncard_le_ncard (Set.inter_subset_left (t := Set.Iio N)) hfin
  rw [Set.ncard_eq_toFinset_card _ hfin] at hle
  omega
