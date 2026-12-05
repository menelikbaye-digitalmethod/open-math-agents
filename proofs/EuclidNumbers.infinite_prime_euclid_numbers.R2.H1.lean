import OMAReductions.R_EuclidNumbers_infinite_prime_euclid_numbers_R2
import Mathlib

-- Step EuclidNumbers.infinite_prime_euclid_numbers.R2.H1: hypothesis H1 of reduction EuclidNumbers.infinite_prime_euclid_numbers.R2
-- Credit: @muhuuh
-- If the set S were finite, every S ∩ [0, N) would have at most #S elements, contradicting the
-- hypothesis at m = #S + 1.

theorem OMA.solution : OMA.R_EuclidNumbers_infinite_prime_euclid_numbers_R2.H1 := by
  intro h
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨N, hN⟩ := h (hfin.toFinset.card + 1)
  have hle := Set.ncard_le_ncard (Set.inter_subset_left (t := Set.Iio N)) hfin
  rw [Set.ncard_eq_toFinset_card _ hfin] at hle
  omega
