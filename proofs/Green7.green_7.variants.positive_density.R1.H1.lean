import OMAReductions.R_Green7_green_7_variants_positive_density_R1
import Mathlib

open Filter

theorem OMA.solution :
    OMA.R_Green7_green_7_variants_positive_density_R1.H1 := by
  intro hcore a ha
  obtain ⟨m, hm, hfreq⟩ := hcore a ha
  set S := Set.range a with hS
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hIio : ∀ N : ℕ, (Set.Iio N).ncard = N := by
    intro N
    rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
  have hpd : ∀ N : ℕ, S.partialDensity Set.univ N = ((S ∩ Set.Iio N).ncard : ℝ) / N := by
    intro N
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, hIio]
  have hfr : ∃ᶠ N in atTop, 1 / (m : ℝ) ≤ S.partialDensity Set.univ N := by
    rw [Filter.frequently_atTop]
    intro N₀
    obtain ⟨N, hN, hN1, hle⟩ := hfreq N₀
    refine ⟨N, hN, ?_⟩
    rw [hpd]
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN1
    have hleR : (N : ℝ) ≤ m * ((S ∩ Set.Iio N).ncard : ℝ) := by exact_mod_cast hle
    rw [div_le_div_iff₀ hmR hNR]
    linarith
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ => S.partialDensity Set.univ N) :=
    ⟨1, eventually_map.mpr (Eventually.of_forall fun N => Set.partialDensity_le_one S Set.univ N)⟩
  have h := Filter.le_limsup_of_frequently_le hfr hbdd
  have hpos : (0 : ℝ) < 1 / (m : ℝ) := by positivity
  unfold Set.upperDensity
  linarith
