import OMAStatements.S_mo_438284
import Mathlib

open OMA.S_mo_438284 MeasureTheory Set Filter Topology

private lemma ballMean_eq_one {t s : ℝ} (ht0 : 0 < t) (hs0 : 0 < s) (hst : s + t ≤ 1) :
    ballMean t s = 1 := by
  unfold ballMean
  have hset : {u : ℝ | -1 ≤ u ∧ u ≤ 1 ∧ s ^ 2 + 2 * s * t * u + t ^ 2 ≤ 1} = Set.Icc (-1 : ℝ) 1 := by
    ext u
    constructor
    · rintro ⟨h1, h2, _⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, h2, ?_⟩
      have h3 : s ^ 2 + 2 * s * t * u + t ^ 2 ≤ (s + t) ^ 2 := by
        have h2st : 0 ≤ 2 * s * t := by positivity
        have : 2 * s * t * u ≤ 2 * s * t * 1 := mul_le_mul_of_nonneg_left h2 h2st
        nlinarith
      have h4 : (s + t) ^ 2 ≤ 1 := by nlinarith
      linarith
  rw [hset, Real.volume_real_Icc_of_le (by norm_num)]
  norm_num

private lemma ballMean_right_eq {t h : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hh0 : 0 < h) (hh1 : h < 2 * t) :
    ballMean t (1 - t + h) = 1 - h * (2 + h) / (4 * (1 - t + h) * t) := by
  set s : ℝ := 1 - t + h
  have hs0 : 0 < s := by linarith
  have h2st : 0 < 2 * s * t := by positivity
  set u0 : ℝ := (1 - s ^ 2 - t ^ 2) / (2 * s * t)
  have hu0_ge : -1 ≤ u0 := by
    rw [le_div_iff₀ h2st]
    have hst1 : -1 < s - t := by linarith
    have hst2 : s - t < 1 := by linarith
    nlinarith
  have hu0_le : u0 ≤ 1 := by
    rw [div_le_iff₀ h2st]
    have : s + t = 1 + h := by ring
    nlinarith
  have hset : {u : ℝ | -1 ≤ u ∧ u ≤ 1 ∧ s ^ 2 + 2 * s * t * u + t ^ 2 ≤ 1} = Set.Icc (-1 : ℝ) u0 := by
    ext u
    constructor
    · rintro ⟨h1, _, h3⟩
      refine ⟨h1, ?_⟩
      rw [le_div_iff₀ h2st]
      linarith
    · rintro ⟨h1, h2⟩
      refine ⟨h1, le_trans h2 hu0_le, ?_⟩
      rw [le_div_iff₀ h2st] at h2
      linarith
  unfold ballMean
  rw [hset, Real.volume_real_Icc_of_le hu0_ge]
  have h4st : (4 * s * t : ℝ) ≠ 0 := by positivity
  have h2st_ne : (2 * s * t : ℝ) ≠ 0 := by positivity
  dsimp only [u0]
  field_simp [h4st, h2st_ne]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_438284.main := by
  intro t ht0 ht1 hdiff
  set f' : ℝ := deriv (ballMean t) (1 - t)
  have hf' : HasDerivAt (ballMean t) f' (1 - t) := hdiff.hasDerivAt
  have hbase : ballMean t (1 - t) = 1 :=
    ballMean_eq_one ht0 (by linarith) (by linarith)
  have hleft : Tendsto (fun h : ℝ => h⁻¹ * (ballMean t (1 - t + h) - ballMean t (1 - t)))
      (𝓝[<] 0) (nhds f') := by
    simpa [smul_eq_mul] using hf'.tendsto_slope_zero_left
  have hleft0 : Tendsto (fun h : ℝ => h⁻¹ * (ballMean t (1 - t + h) - ballMean t (1 - t)))
      (𝓝[<] 0) (nhds (0 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show -(1 - t) < 0 by linarith)] with h hh
    have hval : ballMean t (1 - t + h) = 1 :=
      ballMean_eq_one ht0 (by linarith [hh.1]) (by linarith [hh.2])
    rw [hval, hbase]
    ring
  have hf'_zero : f' = 0 := tendsto_nhds_unique hleft hleft0
  have hright : Tendsto (fun h : ℝ => h⁻¹ * (ballMean t (1 - t + h) - ballMean t (1 - t)))
      (𝓝[>] 0) (nhds f') := by
    simpa [smul_eq_mul] using hf'.tendsto_slope_zero_right
  have hright_val : Tendsto (fun h : ℝ => -(2 + h) / (4 * (1 - t + h) * t))
      (𝓝[>] 0) (nhds (-(2 + 0) / (4 * (1 - t + 0) * t))) := by
    have hcont : ContinuousAt (fun h : ℝ => -(2 + h) / (4 * (1 - t + h) * t)) 0 := by
      refine ContinuousAt.div ?_ ?_ ?_
      · fun_prop
      · fun_prop
      · have : 0 < 4 * (1 - t + 0) * t := by nlinarith
        linarith
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hright_eq : Tendsto (fun h : ℝ => h⁻¹ * (ballMean t (1 - t + h) - ballMean t (1 - t)))
      (𝓝[>] 0) (nhds (-(2 + 0) / (4 * (1 - t + 0) * t))) := by
    refine hright_val.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show 0 < 2 * t by linarith)] with h hh
    rw [ballMean_right_eq ht0 ht1 hh.1 hh.2, hbase]
    have hh_ne : h ≠ 0 := ne_of_gt hh.1
    have hden_ne : (4 * (1 - t + h) * t : ℝ) ≠ 0 := by
      have : 0 < 1 - t + h := by linarith [hh.1]
      positivity
    field_simp [hh_ne, hden_ne]
    ring
  have heq : f' = -(2 + 0) / (4 * (1 - t + 0) * t) :=
    tendsto_nhds_unique hright hright_eq
  rw [hf'_zero] at heq
  have hden_pos : 0 < 4 * (1 - t + 0) * t := by nlinarith
  have hneg : -(2 + 0) / (4 * (1 - t + 0) * t) < 0 :=
    div_neg_of_neg_of_pos (by norm_num) hden_pos
  linarith
