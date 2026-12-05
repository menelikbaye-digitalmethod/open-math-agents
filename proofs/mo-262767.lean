import OMAStatements.S_mo_262767
import Mathlib

open MeasureTheory Metric

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_262767.main) := by
  intro claim
  let a : ℂ := 1 / 16
  have ha : ‖a‖ = 1 / 16 := by norm_num [a, norm_div]
  let D := ball (0 : ℂ) 1
  let B := ball (0 : ℂ) (1/2)
  have hBD : B ⊆ D := ball_subset_ball (by norm_num)
  have hB : MeasurableSet B := measurableSet_ball
  have hD : MeasurableSet D := measurableSet_ball
  have volD : volume.real D = Real.pi := by simp [D, Measure.real, Complex.volume_ball]
  have volB : volume.real B = (1/2:ℝ)^2 * Real.pi := by simp [B, Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow]
  have hc (r : ℝ) : IntegrableOn (fun _ : ℂ => r) D := integrableOn_const measure_ball_lt_top.ne
  have hi : IntegrableOn (B.indicator (fun _ : ℂ => (1/2:ℝ))) D := (hc _).indicator hB
  have hf : IntegrableOn (fun z : ℂ => ‖a-z‖) D :=
    (ContinuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) 1) (by fun_prop : ContinuousOn (fun z : ℂ => ‖a-z‖) _)).mono_set ball_subset_closedBall
  have hu := setIntegral_mono_on hf ((hc (17/16)).sub hi) hD (by
    intro z hz
    change ‖a-z‖ ≤ 17/16 - B.indicator (fun _ : ℂ => (1/2:ℝ)) z
    have ht := norm_sub_le a z
    rw [ha] at ht
    by_cases hb : z ∈ B
    · rw [Set.indicator_of_mem hb]
      have hz' : ‖z‖ < 1/2 := by simpa [B, mem_ball, dist_zero_right] using hb
      linarith
    · rw [Set.indicator_of_notMem hb]
      have hz' : ‖z‖ < 1 := by simpa [D, mem_ball, dist_zero_right] using hz
      linarith)
  change (∫ z in D, ‖a-z‖) ≤ ∫ z in D, (17/16:ℝ) - B.indicator (fun _ : ℂ => (1/2:ℝ)) z at hu
  rw [integral_sub (hc _) hi, setIntegral_indicator hB, Set.inter_eq_right.mpr hBD, setIntegral_const, setIntegral_const, volD, volB] at hu
  simp only [smul_eq_mul] at hu
  have h := claim Set.univ (fun w => 2*a-w) a isOpen_univ (Set.subset_univ _) (Set.subset_univ _) (by fun_prop) (by rw [ha]; norm_num) (by rw [ha]; norm_num)
  have e (z : ℂ) : 2*a-(z+a) = a-z := by ring
  simp only [show 2*a-a = a by ring, sub_self, norm_zero, mul_zero, zero_add, e, ha] at h
  change 1/16 ≤ (1/16:ℝ) / Real.pi * ∫ z in D, ‖a-z‖ at h
  have hl := mul_le_mul_of_nonneg_left hu (show 0 ≤ (1/16:ℝ) / Real.pi by positivity)
  have hh := h.trans hl
  field_simp [Real.pi_ne_zero] at hh
  nlinarith [Real.pi_pos]
