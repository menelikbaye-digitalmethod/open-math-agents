import OMAStatements.S_mo_55151
import Mathlib
open OMA.S_mo_55151 MeasureTheory Filter Topology
private theorem prob (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) : IsProbabilityMeasure (sums μ n) := by
  induction n with
  | zero => dsimp [sums]; infer_instance
  | succ n ih => dsimp only [sums]; infer_instance
private theorem cf (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) (n : ℕ) : charFun (sums μ n) t = charFun μ t ^ n := by
  induction n with
  | zero => simp [sums, charFun_apply_real]
  | succ n ih => haveI := prob μ n; rw [sums, charFun_conv, ih, pow_succ]
private theorem bound (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) : ‖a^n-b^n‖ ≤ n * ‖a-b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := norm_add_le ((a^n-b^n)*a) (b^n*(a-b))
    rw [norm_mul, norm_mul, norm_pow] at h
    have e : a^(n+1)-b^(n+1) = (a^n-b^n)*a+b^n*(a-b) := by ring
    rw [e]; apply h.trans
    have h1 := mul_le_mul_of_nonneg_left ha (norm_nonneg (a^n-b^n))
    have h2 := mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg b) hb (n:=n)) (norm_nonneg (a-b))
    push_cast; linarith

theorem OMA.solution : type_of% @OMA.S_mo_55151.main := by
  intro S D hs ⟨C,hC,h⟩ A hA
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_const_div_atTop_nhds_zero_nat (C*t^2))
  · exact Eventually.of_forall fun n => norm_nonneg _
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    let u := (n : ℝ)⁻¹ * t
    have eq : charFun (S : Measure ℝ) u ^ n = charFun (S : Measure ℝ) t := by
      rw [hs,hs, ← Complex.ofReal_pow, ← Real.exp_nat_mul]; congr 2
      dsimp [u]; rw [abs_mul, abs_of_pos (inv_pos.mpr hn')]; field_simp
    rw [hA, averages, charFun_map_mul, cf, ← eq]
    apply (bound _ _ (norm_charFun_le_one _) (norm_charFun_le_one _) n).trans
    calc
      _ ≤ (n:ℝ)*(C*u^2) := mul_le_mul_of_nonneg_left (h u) hn'.le
      _ = _ := by dsimp [u]; field_simp
