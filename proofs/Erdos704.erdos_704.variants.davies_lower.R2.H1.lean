import OMAReductions.R_Erdos704_erdos_704_variants_davies_lower_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos704_erdos_704_variants_davies_lower_R2.H1 := by
  unfold OMA.R_Erdos704_erdos_704_variants_davies_lower_R2.H1
  intro h c hc
  obtain ⟨hc0, hc2⟩ := hc
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hc2)
  filter_upwards [h m] with n hn k hk
  have hkey := hn k hk
  have hk' : (2 * (m : ℝ) + 1) ^ n ≤ (k : ℝ) * ((m : ℝ) + 1) ^ n := by exact_mod_cast hkey
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hcle : c ≤ (2 * (m : ℝ) + 1) / ((m : ℝ) + 1) := by
    rw [le_div_iff₀ hm1]
    have h' : 1 / ((m : ℝ) + 1) < 2 - c := hm
    rw [div_lt_iff₀ hm1] at h'
    nlinarith
  calc c ^ n ≤ ((2 * (m : ℝ) + 1) / ((m : ℝ) + 1)) ^ n := pow_le_pow_left₀ hc0.le hcle n
    _ = (2 * (m : ℝ) + 1) ^ n / ((m : ℝ) + 1) ^ n := div_pow _ _ _
    _ ≤ (k : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      exact hk'
