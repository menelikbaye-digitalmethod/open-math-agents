import OMAStatements.S_mo_184882
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal Topology
open OMA.S_mo_184882
private theorem free_norm (f : ℝ → ℂ) (t x : ℝ) : ‖free f t x‖ = ‖f x‖ := by
  simp [free, norm_mul, Complex.norm_exp, Complex.mul_re]
private noncomputable def profile (x : ℝ) : ℂ := if 1 < x then ((x⁻¹ : ℝ) : ℂ) else 0
private theorem profile_meas : Measurable profile := by
  exact Measurable.ite (measurableSet_Ioi (a := (1 : ℝ))) (Complex.continuous_ofReal.measurable.comp measurable_inv) measurable_const
private theorem profile_sq : Integrable (fun x => ‖profile x‖ ^ 2) := by
  have h : IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_iff (by norm_num)).2 (by norm_num)
  rw [← integrable_indicator_iff measurableSet_Ioi] at h
  apply h.congr
  apply Eventually.of_forall
  intro x
  by_cases hx : 1 < x
  · have hp : 0 < x := by linarith
    rw [Set.indicator_of_mem (show x ∈ Ioi 1 from hx)]
    simp [profile, hx, Real.rpow_neg hp.le, inv_pow, abs_of_pos hp]
  · simp [profile, hx, show x ∉ Ioi (1 : ℝ) from hx]
private theorem free_meas (t : ℝ) : Measurable (free profile t) := by
  have h : Continuous fun x : ℝ => Complex.exp (-(t * freq x : ℝ) * Complex.I) := by
    unfold freq
    fun_prop
  exact h.measurable.mul profile_meas
private theorem free_mem (t : ℝ) : MemLp (free profile t) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm (free_meas t).aestronglyMeasurable).2
  simpa only [free_norm] using profile_sq
private theorem free_cont (s : ℝ) : Tendsto (fun t : ℝ => ∫ x : ℝ, ‖free profile t x - free profile s x‖ ^ 2) (𝓝 s) (𝓝 0) := by
  have hc : Continuous (fun t : ℝ => ∫ x : ℝ, ‖free profile t x - free profile s x‖ ^ 2) := by
    apply continuous_of_dominated (bound := fun x => 4 * ‖profile x‖ ^ 2)
    · intro t
      exact (((free_meas t).sub (free_meas s)).norm.pow_const 2).aestronglyMeasurable
    · intro t
      apply Eventually.of_forall
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h := norm_sub_le (free profile t x) (free profile s x)
      simp only [free_norm] at h
      nlinarith [sq_le_sq' (by linarith [norm_nonneg (free profile t x - free profile s x), norm_nonneg (profile x)] : -(‖profile x‖ + ‖profile x‖) ≤ ‖free profile t x - free profile s x‖) h]
    · exact profile_sq.const_mul 4
    · apply Eventually.of_forall
      intro x
      unfold free
      fun_prop
  simpa using hc.continuousAt.tendsto (x := s)
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_184882.main) := by
  intro h
  have hfin := (h profile free_mem free_cont 0 (by simp)).2
  have hs (t x : ℝ) : ‖smoothed profile 0 t x‖ = ‖profile x‖ := by
    simpa [smoothed] using free_norm profile t x
  simp only [hs] at hfin
  have hi : (∫⁻ x : ℝ, ENNReal.ofReal ((1 + freq x) * ‖profile x‖ ^ 2)) = ∞ := by
    apply top_unique
    calc
      ∞ = ∫⁻ x : ℝ, (Ioi (1 : ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) x := by
        simp [lintegral_indicator measurableSet_Ioi, Real.volume_Ioi]
      _ ≤ _ := by
        apply lintegral_mono
        intro x
        by_cases hx : 1 < x
        · have hp : 0 < x := by linarith
          rw [Set.indicator_of_mem (show x ∈ Ioi 1 from hx)]
          simp only [profile, if_pos hx, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hp]
          rw [← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          have hπ := Real.pi_gt_three
          unfold freq
          field_simp
          nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) (show 0 ≤ 4 * Real.pi ^ 2 - 1 by nlinarith)]
        · simp [Set.indicator_of_notMem (show x ∉ Ioi (1 : ℝ) from hx)]
  rw [hi, lintegral_const] at hfin
  simp [Real.volume_Icc] at hfin
