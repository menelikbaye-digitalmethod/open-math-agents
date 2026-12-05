import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
import Mathlib

/-!
# Step H1 of reduction Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H1.R1.H4.R1.H3.R1

Source-scale asymptotics. With `L = log z`, `w = L / (log L)²`, `B = L / log w`: from `(log L)² ≤ 16 √L`
(two applications of `log y ≤ 2 √y`) we get `w ≥ √L / 16 → ∞` and `B ≥ √L / 2 → ∞`; eventually
`log B = log L - log log w ≤ log L - 2 log 16 ≤ 2 log w` (once `log w ≥ 256`); finally
`(log Y / log w + 2 - 1/100) / B = (log Y + 1.99 log w) / L` with `2L - 2 log L - log 2 ≤ log Y ≤ 2L`
and `log w ≤ log L`, so the squeeze `2 ± O(log L / L)` gives the limit `2`.
-/

open Filter Finset MeasureTheory Set Real
open scoped Classical Topology ENNReal

namespace P36M1

lemma log_le_two_sqrt {y : ℝ} (hy : 0 < y) : Real.log y ≤ 2 * √y := by
  have h1 : Real.log (√y) = Real.log y / 2 := Real.log_sqrt hy.le
  have h2 : Real.log (√y) ≤ √y - 1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy)
  linarith

/-- `(log L)² ≤ 16 √L`, hence `L / (log L)² ≥ √L / 16`. -/
lemma sq_log_le {L : ℝ} (hL : 1 ≤ L) : (Real.log L) ^ 2 ≤ 16 * √L := by
  have hL0 : 0 < L := by linarith
  have hs : 0 < √L := Real.sqrt_pos.mpr hL0
  have h1 : Real.log L = 2 * Real.log (√L) := by rw [Real.log_sqrt hL0.le]; ring
  have h2 : Real.log (√L) ≤ 2 * √(√L) := log_le_two_sqrt hs
  have h0 : 0 ≤ Real.log L := Real.log_nonneg hL
  have h3 : Real.log L ≤ 4 * √(√L) := by linarith
  have h4 : (√(√L)) ^ 2 = √L := Real.sq_sqrt hs.le
  calc (Real.log L) ^ 2 ≤ (4 * √(√L)) ^ 2 := pow_le_pow_left₀ h0 h3 2
    _ = 16 * √L := by rw [mul_pow, h4]; norm_num

lemma w_ge {L : ℝ} (hL : Real.exp 1 ≤ L) : √L / 16 ≤ L / (Real.log L) ^ 2 := by
  have hL1 : 1 ≤ L := le_trans (by have := Real.add_one_le_exp 1; linarith) hL
  have hL0 : 0 < L := by linarith
  have hlog1 : 1 ≤ Real.log L := by rw [Real.le_log_iff_exp_le hL0]; exact hL
  have hlpos : 0 < (Real.log L) ^ 2 := by positivity
  rw [le_div_iff₀ hlpos]
  have h := sq_log_le hL1
  have hs : √L * √L = L := Real.mul_self_sqrt hL0.le
  have hs0 : 0 ≤ √L := Real.sqrt_nonneg L
  nlinarith

lemma w_le {L : ℝ} (hL : Real.exp 1 ≤ L) : L / (Real.log L) ^ 2 ≤ L := by
  have hL1 : 1 ≤ L := le_trans (by have := Real.add_one_le_exp 1; linarith) hL
  have hL0 : 0 < L := by linarith
  have hlog1 : 1 ≤ Real.log L := by rw [Real.le_log_iff_exp_le hL0]; exact hL
  rw [div_le_iff₀ (by positivity)]
  have h1 : 1 ≤ (Real.log L) ^ 2 := by nlinarith
  exact le_mul_of_one_le_right hL0.le h1

theorem main : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1
  intro w Y B
  have hlog : Tendsto (fun z : ℝ => Real.log z) atTop atTop := Real.tendsto_log_atTop
  -- eventually log z ≥ e
  have hLe : ∀ᶠ z : ℝ in atTop, Real.exp 1 ≤ Real.log z := hlog.eventually_ge_atTop _
  have hsq : Tendsto (fun z : ℝ => √(Real.log z) / 16) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp hlog).atTop_div_const (by norm_num)
  have hw : Tendsto w atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hsq
    filter_upwards [hLe] with z hz
    exact w_ge hz
  -- eventually w z ≥ exp 256
  have hwbig : ∀ᶠ z : ℝ in atTop, Real.exp 256 ≤ w z := hw.eventually_ge_atTop _
  have hw_pos : ∀ᶠ z : ℝ in atTop, 1 < w z := hw.eventually_gt_atTop 1
  -- log w z ≤ log (log z) and log w z > 0
  have hB_ge : ∀ᶠ z : ℝ in atTop, √(Real.log z) / 2 ≤ B z := by
    filter_upwards [hLe, hw_pos] with z hz hw1
    have hL0 : 0 < Real.log z := lt_of_lt_of_le (Real.exp_pos 1) hz
    have hlw0 : 0 < Real.log (w z) := Real.log_pos hw1
    have hlw : Real.log (w z) ≤ Real.log (Real.log z) :=
      Real.log_le_log (by linarith) (w_le hz)
    have hll : Real.log (Real.log z) ≤ 2 * √(Real.log z) := log_le_two_sqrt hL0
    have hs : √(Real.log z) * √(Real.log z) = Real.log z := Real.mul_self_sqrt hL0.le
    have hs0 : 0 < √(Real.log z) := Real.sqrt_pos.mpr hL0
    show √(Real.log z) / 2 ≤ Real.log z / Real.log (w z)
    rw [div_le_div_iff₀ (by norm_num) hlw0]
    nlinarith
  have hB : Tendsto B atTop atTop := by
    refine tendsto_atTop_mono' atTop hB_ge ?_
    exact (Real.tendsto_sqrt_atTop.comp hlog).atTop_div_const (by norm_num)
  refine ⟨hw, hB, ?_, ?_⟩
  · filter_upwards [hLe, hwbig] with z hz hwz
    have hL0 : 0 < Real.log z := lt_of_lt_of_le (Real.exp_pos 1) hz
    have hw0 : 0 < w z := lt_of_lt_of_le (Real.exp_pos _) hwz
    have hlw : 256 ≤ Real.log (w z) := by rw [Real.le_log_iff_exp_le hw0]; exact hwz
    have hlw0 : 0 < Real.log (w z) := by linarith
    -- log B = log L - log log w
    have hlogB : Real.log (B z) = Real.log (Real.log z) - Real.log (Real.log (w z)) :=
      Real.log_div hL0.ne' hlw0.ne'
    -- 2 log w ≥ log L - 2 log 16
    have hwge := w_ge hz
    have hsq0 : 0 < √(Real.log z) / 16 := by positivity
    have h1 : Real.log (√(Real.log z) / 16) ≤ Real.log (w z) := Real.log_le_log hsq0 hwge
    have h2 : Real.log (√(Real.log z) / 16) = Real.log (Real.log z) / 2 - Real.log 16 := by
      rw [Real.log_div (Real.sqrt_pos.mpr hL0).ne' (by norm_num), Real.log_sqrt hL0.le]
    have h3 : Real.log 256 ≤ Real.log (Real.log (w z)) := Real.log_le_log (by norm_num) hlw
    have h4 : Real.log 256 = 2 * Real.log 16 := by
      rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [hlogB]
    linarith
  · -- squeeze
    have hratio : Tendsto (fun z : ℝ => Real.log (Real.log z) / Real.log z) atTop (𝓝 0) := by
      have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hlog
      exact this.congr (fun z => by simp)
    have hinv : Tendsto (fun z : ℝ => (Real.log z)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hlog
    have hlo : Tendsto (fun z : ℝ => 2 - 2 * (Real.log (Real.log z) / Real.log z) -
        (Real.log z)⁻¹) atTop (𝓝 2) := by
      have := ((tendsto_const_nhds (x := (2 : ℝ))).sub (hratio.const_mul 2)).sub hinv
      simpa using this
    have hhi : Tendsto (fun z : ℝ => 2 + 2 * (Real.log (Real.log z) / Real.log z)) atTop
        (𝓝 2) := by
      have := (tendsto_const_nhds (x := (2 : ℝ))).add (hratio.const_mul 2)
      simpa using this
    have hzbig : ∀ᶠ z : ℝ in atTop, 2 * (Real.log z) ^ 2 ≤ z ^ 2 / (Real.log z) ^ 2 := by
      -- z^2 / log^2 ≥ 2 log^2 ⟸ z^2 ≥ 2 log^4; use log z ≤ 2√z
      filter_upwards [eventually_ge_atTop (512 : ℝ), hLe] with z hz1 hz
      have hz0 : 0 < z := by linarith
      have h4 := sq_log_le (show (1 : ℝ) ≤ z by linarith)
      have hs : √z * √z = z := Real.mul_self_sqrt hz0.le
      have hl0 : 0 ≤ (Real.log z) ^ 2 := sq_nonneg _
      have h5 : (Real.log z) ^ 2 * (Real.log z) ^ 2 ≤ 256 * z := by
        have := mul_le_mul h4 h4 hl0 (by positivity)
        nlinarith
      rw [le_div_iff₀ (by have : 0 < Real.log z := lt_of_lt_of_le (Real.exp_pos 1) hz; positivity)]
      nlinarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hLe, hw_pos, hzbig, eventually_ge_atTop (1 : ℝ)] with z hz hw1 hzb hz1
      have hL0 : 0 < Real.log z := lt_of_lt_of_le (Real.exp_pos 1) hz
      have hlw0 : 0 < Real.log (w z) := Real.log_pos hw1
      have hz0 : 0 < z := by linarith
      set q := z ^ 2 / (Real.log z) ^ 2 with hq
      have hq2 : 2 ≤ q := by
        have : 1 ≤ (Real.log z) ^ 2 := by
          have : 1 ≤ Real.log z := by
            have := Real.add_one_le_exp 1; linarith
          nlinarith
        linarith
      have hY : q / 2 ≤ (Y z : ℝ) := by
        have := Nat.lt_floor_add_one q
        show q / 2 ≤ ((⌊q⌋₊ : ℕ) : ℝ)
        linarith
      have hYpos : 0 < (Y z : ℝ) := by linarith
      have hlogY : Real.log (q / 2) ≤ Real.log (Y z) := Real.log_le_log (by linarith) hY
      have hlogq : Real.log (q / 2) = 2 * Real.log z - 2 * Real.log (Real.log z) - Real.log 2 := by
        rw [hq, Real.log_div (by positivity) (by norm_num), Real.log_div (by positivity) (by positivity),
          Real.log_pow, Real.log_pow]
        push_cast
        ring
      have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      -- the expression equals (log Y + 1.99 log w) / log z
      have hexpr : (Real.log (Y z) / Real.log (w z) + 2 - 1 / 100) / B z =
          (Real.log (Y z) + (2 - 1 / 100) * Real.log (w z)) / Real.log z := by
        show (Real.log (Y z) / Real.log (w z) + 2 - 1 / 100) / (Real.log z / Real.log (w z)) = _
        have h1 := hlw0.ne'
        have h2 := hL0.ne'
        field_simp
        ring
      rw [hexpr, le_div_iff₀ hL0]
      have e1 : (2 - 2 * (Real.log (Real.log z) / Real.log z) - (Real.log z)⁻¹) * Real.log z =
          2 * Real.log z - 2 * Real.log (Real.log z) - 1 := by
        field_simp
      rw [e1]
      nlinarith
    · filter_upwards [hLe, hw_pos, eventually_ge_atTop (1 : ℝ)] with z hz hw1 hz1
      have hL0 : 0 < Real.log z := lt_of_lt_of_le (Real.exp_pos 1) hz
      have hlw0 : 0 < Real.log (w z) := Real.log_pos hw1
      have hz0 : 0 < z := by linarith
      have hexpr : (Real.log (Y z) / Real.log (w z) + 2 - 1 / 100) / B z =
          (Real.log (Y z) + (2 - 1 / 100) * Real.log (w z)) / Real.log z := by
        show (Real.log (Y z) / Real.log (w z) + 2 - 1 / 100) / (Real.log z / Real.log (w z)) = _
        have h1 := hlw0.ne'
        have h2 := hL0.ne'
        field_simp
        ring
      rw [hexpr, div_le_iff₀ hL0]
      have hlw : Real.log (w z) ≤ Real.log (Real.log z) := Real.log_le_log (by linarith) (w_le hz)
      have hYle : Real.log (Y z) ≤ 2 * Real.log z := by
        rcases Nat.eq_zero_or_pos (Y z) with h0 | hpos
        · rw [h0, Nat.cast_zero, Real.log_zero]; linarith
        · have hYpos : (0 : ℝ) < Y z := by exact_mod_cast hpos
          have h1 : (Y z : ℝ) ≤ z ^ 2 / (Real.log z) ^ 2 := Nat.floor_le (by positivity)
          have h2 : z ^ 2 / (Real.log z) ^ 2 ≤ z ^ 2 := by
            have : 1 ≤ (Real.log z) ^ 2 := by
              have : 1 ≤ Real.log z := by have := Real.add_one_le_exp 1; linarith
              nlinarith
            rw [div_le_iff₀ (by positivity)]
            nlinarith [sq_nonneg z]
          have h3 := Real.log_le_log hYpos (h1.trans h2)
          rw [Real.log_pow] at h3
          push_cast at h3
          linarith
      have e2 : (2 + 2 * (Real.log (Real.log z) / Real.log z)) * Real.log z =
          2 * Real.log z + 2 * Real.log (Real.log z) := by
        field_simp
      rw [e2]
      nlinarith

end P36M1

theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 :=
  P36M1.main
