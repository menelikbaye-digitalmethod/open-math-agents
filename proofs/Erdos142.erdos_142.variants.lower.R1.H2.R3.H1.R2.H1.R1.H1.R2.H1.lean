import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H1.R2.H1
-- Credit: @weed1231

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2.H1 := by
  intro f g hg N
  have hb : BddAbove ((fun m => f m / g m) '' (Finset.Ico 2 N : Set ℕ)) :=
    ((Finset.Ico 2 N).finite_toSet.image (fun m => f m / g m)).bddAbove
  obtain ⟨B, hB⟩ := hb
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro m hm hmN
  have hratio : f m / g m ≤ max 1 B :=
    (hB ⟨m, Finset.mem_Ico.mpr ⟨hm, hmN⟩, rfl⟩).trans (le_max_right _ _)
  exact (div_le_iff₀ (hg m hm)).mp hratio
