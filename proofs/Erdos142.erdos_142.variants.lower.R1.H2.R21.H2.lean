import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R21
import Mathlib
/-!
Erdős 142, step lower.R1.H2.R21.H2: scale bookkeeping for the regularization iteration.

Let `L = log N`. From `2 ^ s ≤ L ^ 2` we get `s log 2 ≤ 2 log L`, hence `s log L ≤ 3 (log L) ^ 2`
since `log 2 > 2 / 3`. Taking logarithms in `N ≤ ⌊L⌋ ^ s N'` gives
`L ≤ s log ⌊L⌋ + log N' ≤ 3 (log L) ^ 2 + log N'`, and `6 (log L) ^ 2 ≤ L` for large `N`
because `(log x) ^ 2 = o (x)`. So `L ≤ L / 2 + log N'`.
-/

namespace OMA.Erdos142_R1_H2_R21_H2

open Filter Real Asymptotics

lemma scale_of_large {N : ℕ} (hN1 : 1 ≤ N) (hL1 : 1 ≤ log (N : ℝ))
    (hsmall : 6 * log (log (N : ℝ)) ^ 2 ≤ log (N : ℝ)) (s N' : ℕ)
    (hs : (2 : ℝ) ^ s ≤ log (N : ℝ) ^ 2)
    (hN : (N : ℝ) ≤ (⌊log (N : ℝ)⌋₊ : ℝ) ^ s * (N' : ℝ)) :
    log (N : ℝ) ≤ 2 * log (N' : ℝ) := by
  set L := log (N : ℝ) with hLdef
  have hfl : 1 ≤ ⌊L⌋₊ := Nat.le_floor (by exact_mod_cast hL1)
  have hflR : (1 : ℝ) ≤ (⌊L⌋₊ : ℝ) := by exact_mod_cast hfl
  have hflL : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le (by linarith)
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN'pos : (0 : ℝ) < (N' : ℝ) := by
    rcases Nat.eq_zero_or_pos N' with h | h
    · rw [h, Nat.cast_zero, mul_zero] at hN
      linarith
    · exact_mod_cast h
  have hpowpos : (0 : ℝ) < (⌊L⌋₊ : ℝ) ^ s := pow_pos (by linarith) s
  have h1 : (s : ℝ) * log 2 ≤ 2 * log L := by
    have := log_le_log (pow_pos two_pos s) hs
    rwa [log_pow, log_pow] at this
  have h2 : L ≤ (s : ℝ) * log (⌊L⌋₊ : ℝ) + log (N' : ℝ) := by
    have := log_le_log (by linarith) hN
    rwa [log_mul hpowpos.ne' hN'pos.ne', log_pow] at this
  have hℓ : 0 ≤ log L := log_nonneg hL1
  have hfloorlog : log (⌊L⌋₊ : ℝ) ≤ log L := log_le_log (by linarith) hflL
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have h3 : (s : ℝ) * log (⌊L⌋₊ : ℝ) ≤ (s : ℝ) * log L :=
    mul_le_mul_of_nonneg_left hfloorlog hs0
  have h4 : (s : ℝ) * log 2 * log L ≤ 2 * log L * log L :=
    mul_le_mul_of_nonneg_right h1 hℓ
  have hlog2 : (2 : ℝ) / 3 ≤ log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this
    linarith
  have h5 : (s : ℝ) * log L * (2 / 3) ≤ (s : ℝ) * log L * log 2 :=
    mul_le_mul_of_nonneg_left hlog2 (mul_nonneg hs0 hℓ)
  have h6 : (s : ℝ) * log L ≤ 3 * log L ^ 2 := by nlinarith
  linarith

end OMA.Erdos142_R1_H2_R21_H2

open Filter Real Asymptotics in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21.H2 := by
  have hLog : Tendsto (fun N : ℕ ↦ log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hO : ∀ᶠ x : ℝ in atTop, ‖log x ^ 2‖ ≤ (1 / 6) * ‖id x‖ :=
    (isLittleO_pow_log_id_atTop (n := 2)).bound (by norm_num)
  have hev : ∀ᶠ N : ℕ in atTop, 6 * log (log (N : ℝ)) ^ 2 ≤ log (N : ℝ) := by
    filter_upwards [hLog.eventually hO, hLog.eventually_ge_atTop 1] with N hN hL1
    rw [Real.norm_of_nonneg (sq_nonneg _), id, Real.norm_of_nonneg (by linarith)] at hN
    linarith
  filter_upwards [eventually_ge_atTop 1, hLog.eventually_ge_atTop 1, hev] with N hN1 hL1 hsm
  exact OMA.Erdos142_R1_H2_R21_H2.scale_of_large hN1 hL1 hsm
