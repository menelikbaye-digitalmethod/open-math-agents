import OMAReductions.R_Erdos158_erdos_158_R2
import Mathlib

open Filter Set

theorem OMA.solution : OMA.R_Erdos158_erdos_158_R2.H1 := by
  intro hcore A hI hB
  set u : ℕ → ℝ := fun N => ((A ∩ Iio N).ncard : ℝ) * (N : ℝ) ^ (- 1 / 2 : ℝ) with hu
  have hu0 : ∀ N, 0 ≤ u N := fun N =>
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hbdd : IsBoundedUnder (· ≥ ·) atTop u :=
    ⟨0, eventually_map.mpr (Eventually.of_forall hu0)⟩
  have hfreq : ∀ k : ℕ, ∃ᶠ N in atTop, u N ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    rw [frequently_atTop]
    intro N₀
    obtain ⟨N, hN, hlt⟩ := hcore A hI hB (k + 1) (N₀ + 1)
    refine ⟨N, by omega, ?_⟩
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    set s : ℝ := (N : ℝ) ^ (1 / 2 : ℝ) with hs
    have ht : 0 < s := Real.rpow_pos_of_pos hNpos _
    have ht2 : s ^ 2 = N := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
    have hneg : (N : ℝ) ^ (- 1 / 2 : ℝ) = s⁻¹ := by
      rw [show (- 1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hNpos.le]
    have hlt' : (((k : ℝ) + 1) * ((A ∩ Iio N).ncard : ℝ)) ^ 2 < s ^ 2 := by
      rw [ht2, mul_pow]; exact_mod_cast hlt
    have hle : ((k : ℝ) + 1) * ((A ∩ Iio N).ncard : ℝ) ≤ s := by
      by_contra h; push_neg at h
      have := pow_lt_pow_left₀ h ht.le (by norm_num : (2 : ℕ) ≠ 0); linarith
    show ((A ∩ Iio N).ncard : ℝ) * (N : ℝ) ^ (- 1 / 2 : ℝ) ≤ 1 / ((k : ℝ) + 1)
    rw [hneg, ← div_eq_mul_inv, div_le_div_iff₀ ht (by positivity)]; linarith
  have hcob : IsCoboundedUnder (· ≥ ·) atTop u := by
    refine ⟨1, fun a ha => ?_⟩
    have ha' : ∀ᶠ N in atTop, a ≤ u N := ha
    obtain ⟨N, h1, h2⟩ := (ha'.and_frequently (hfreq 0)).exists
    have e : (1 : ℝ) / (((0 : ℕ) : ℝ) + 1) = 1 := by norm_num
    rw [e] at h2
    show a ≤ 1
    linarith
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    have := Filter.liminf_le_of_frequently_le (hfreq k) hbdd
    linarith
  · exact Filter.le_liminf_of_le hcob (Eventually.of_forall hu0)
