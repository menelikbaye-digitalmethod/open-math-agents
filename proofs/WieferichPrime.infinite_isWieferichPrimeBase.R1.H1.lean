import OMAReductions.R_WieferichPrime_infinite_isWieferichPrimeBase_R1
import Mathlib

-- Step WieferichPrime.infinite_isWieferichPrimeBase.R1.H1: hypothesis H1 of reduction WieferichPrime.infinite_isWieferichPrimeBase.R1
-- Credit: @muhuuh
-- If the set S were finite, every S ∩ [0, N) would have at most #S elements, contradicting the
-- hypothesis at m = #S + 1.

theorem OMA.solution : OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R1.H1 := by
  intro h a
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨N, hN⟩ := h a (hfin.toFinset.card + 1)
  have hle := Set.ncard_le_ncard (Set.inter_subset_left (t := Set.Iio N)) hfin
  rw [Set.ncard_eq_toFinset_card _ hfin] at hle
  omega
